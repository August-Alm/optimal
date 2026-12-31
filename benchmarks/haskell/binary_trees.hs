module Main where

import Data.Maybe (fromMaybe, listToMaybe)
import System.Environment (getArgs)
import Text.Read (readMaybe)

data Tree = Leaf | Node Tree Tree

report :: String -> Int -> Int -> String
report s d c =
  s ++ " of depth " ++ show d ++
  "\t check:" ++ show c ++ "\n"

min_depth :: Int
min_depth = 4

get_max_depth :: IO Int
get_max_depth = do
  args <- getArgs
  return (max (min_depth + 2) (fromMaybe 10 (listToMaybe args >>= readMaybe)))

check :: Tree -> Int
check t = case t of
  Leaf -> 1
  Node l r -> check l + check r + 1

make :: Int -> Tree
make d =
  if d == 0 then Leaf
  else
    let d2 = d - 1
    in Node (make d2) (make d2)

sum_acc :: Int -> Int -> Int -> Int
sum_acc d n acc =
  if n <= 0 then acc
  else sum_acc d (n - 1) (acc + check (make d))

sum_trees :: Int -> Int -> Int
sum_trees d n = sum_acc d n 0

depth :: Int -> Int -> String
depth d m =
  if d > m then ""
  else
    let n = 2 ^ (m - d + min_depth)
    in report "trees" d (sum_trees d n) ++ depth (d + 2) m

run :: Int -> String
run max_depth =
  let stretch_depth = max_depth + 1
      stretch = make stretch_depth
      stretch_report = report "stretch tree" stretch_depth (check stretch)
      long = make max_depth
  in stretch_report ++ depth min_depth max_depth ++
     report "long-lived tree" max_depth (check long)

main :: IO ()
main = do
  max_depth <- get_max_depth
  putStr (run max_depth)