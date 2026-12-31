module Main where

import Data.ByteString (ByteString)
import qualified Data.ByteString as String
import System.IO.Error (catchIOError)

type Board = ByteString

from_str :: ByteString -> Maybe Board
from_str text = if String.length text == 81 then Just text else Nothing

to_str :: Board -> ByteString
to_str board = board

byte_at :: ByteString -> Int -> Int
byte_at text idx = fromIntegral (String.index text idx)

get :: Board -> Int -> Int -> Int
get board row col =
  let d = byte_at board (9 * row + col) - 48
  in if d < 1 then 0 else if d > 9 then 0 else d

type Masks = (Int, Int, Int)

unit_scale :: Int -> Int
unit_scale idx =
  if idx `rem` 3 == 0 then 1 else if idx `rem` 3 == 1 then 262144 else 68719476736

mask :: Masks -> Int -> Int
mask units idx =
  let (a, b, c) = units
      group = if idx < 3 then a else if idx < 6 then b else c
  in group `quot` unit_scale idx `rem` 262144

mark :: Masks -> Int -> Int -> Masks
mark units idx bit =
  let (a, b, c) = units
      delta = bit * unit_scale idx
  in if idx < 3 then (a + delta, b, c)
     else if idx < 6 then (a, b + delta, c)
     else (a, b, c + delta)

box :: Int -> Int
box idx = idx `quot` 27 * 3 + idx `rem` 9 `quot` 3

occupied :: Masks -> Masks -> Masks -> Int -> Int
occupied rows cols boxes idx =
  mask rows (idx `quot` 9) + mask cols (idx `rem` 9) + mask boxes (box idx)

count_candidates :: Int -> Int -> Int
count_candidates used digits =
  if digits == 0 then 0
  else
    let j = if used `rem` 4 == 0 then 1 else 0
    in j + count_candidates (used `quot` 4) (digits - 1)

choose_cell :: Masks -> Masks -> Masks -> ByteString -> Int -> Int -> Int -> Int
choose_cell rows cols boxes empty pos best limit =
  if pos == String.length empty then best
  else
    let used = occupied rows cols boxes (byte_at empty pos)
        count = count_candidates used 9
    in if count == 0 then -1
       else if count == 1 then pos
       else if count < limit then
         choose_cell rows cols boxes empty (pos + 1) pos count
       else
         choose_cell rows cols boxes empty (pos + 1) best limit

data Moves = Done | Move Int Int Moves

search :: Masks -> Masks -> Masks -> ByteString -> Maybe Moves
search rows cols boxes empty =
  if String.null empty then Just Done
  else
    let pos = choose_cell rows cols boxes empty 0 0 10
    in if pos < 0 then Nothing
       else
         let idx = byte_at empty pos
             rest = String.take pos empty <> String.drop (pos + 1) empty
         in try_num rows cols boxes rest idx (occupied rows cols boxes idx) 1 1

try_num :: Masks -> Masks -> Masks -> ByteString -> Int -> Int -> Int -> Int -> Maybe Moves
try_num rows cols boxes rest idx used num bit =
  if num > 9 then Nothing
  else if used `rem` 4 == 0 then
    attempt rows cols boxes rest idx used num bit
  else try_num rows cols boxes rest idx (used `quot` 4) (num + 1) (bit * 4)

attempt :: Masks -> Masks -> Masks -> ByteString -> Int -> Int -> Int -> Int -> Maybe Moves
attempt rows cols boxes rest idx used num bit =
  let next_rows = mark rows (idx `quot` 9) bit
      next_cols = mark cols (idx `rem` 9) bit
      next_boxes = mark boxes (box idx) bit
  in case search next_rows next_cols next_boxes rest of
       Nothing -> try_num rows cols boxes rest idx (used `quot` 4) (num + 1) (bit * 4)
       Just tail_moves -> Just (Move idx num tail_moves)

seed :: Masks -> Int -> Int -> Masks
seed units idx bit =
  if mask units idx `quot` bit `rem` 4 == 0 then mark units idx bit else units

prepare :: Board -> Int -> Masks -> Masks -> Masks -> ByteString -> Maybe Moves
prepare board idx rows cols boxes empty =
  if idx < 0 then search rows cols boxes empty
  else
    let digit = get board (idx `quot` 9) (idx `rem` 9)
    in if digit == 0 then
         prepare board (idx - 1) rows cols boxes (String.cons (fromIntegral idx) empty)
       else
         let bit = 4 ^ (digit - 1)
             next_rows = seed rows (idx `quot` 9) bit
             next_cols = seed cols (idx `rem` 9) bit
             next_boxes = seed boxes (box idx) bit
         in prepare board (idx - 1) next_rows next_cols next_boxes empty

cell :: Moves -> Int -> Int
cell moves idx = case moves of
  Done -> 0
  Move pos digit tail_moves -> if pos == idx then digit else cell tail_moves idx

render :: ByteString -> Moves -> Int -> ByteString
render cells moves idx =
  if idx == 81 then String.empty
  else
    let digit = cell moves idx
        value = if digit == 0 then byte_at cells idx else 48 + digit
    in String.cons (fromIntegral value) (render cells moves (idx + 1))

solve :: Board -> Maybe Board
solve board =
  let blank = (0, 0, 0)
  in case prepare board 80 blank blank blank String.empty of
       Nothing -> Nothing
       Just moves -> Just (render board moves 0)

solve_from_str :: ByteString -> Maybe Board
solve_from_str text = from_str text >>= solve

score :: ByteString -> Int
score puzzle = case solve_from_str puzzle of
  Nothing -> 0
  Just _ -> 1

line_end :: ByteString -> Int -> Int
line_end text pos =
  if pos >= String.length text then pos
  else if byte_at text pos == 10 then pos
  else line_end text (pos + 1)

count_lines :: ByteString -> Int -> Int
count_lines text start =
  if start >= String.length text then 0
  else
    let pos = line_end text start
        len = if byte_at text (pos - 1) == 13 then pos - start - 1 else pos - start
        puzzle = String.take len (String.drop start text)
    in if pos == String.length text then score puzzle
       else score puzzle + count_lines text (pos + 1)

run :: IO ()
run = do
  puzzles <- String.readFile "sudoku.txt"
  print (count_lines puzzles 0)

no_puzzles :: IOError -> IO ()
no_puzzles _ = putStrLn "No puzzles in sudoku.txt\n0"

main :: IO ()
main = catchIOError run no_puzzles