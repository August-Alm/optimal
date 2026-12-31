{-# LANGUAGE OverloadedStrings #-}

import qualified Data.ByteString.Char8 as BS
import Data.Int (Int64)
import System.Environment (getArgs)
import Prelude


defaultInput :: Int64
defaultInput = 410

multMatricesTr :: [[Int64]] -> [[Int64]] -> [[Int64]]
multMatricesTr rows cols =
  case rows of
    [] -> []
    row : rest -> fmap (prodEscalar row) cols : multMatricesTr rest cols

prodEscalar :: [Int64] -> [Int64] -> Int64
prodEscalar v1 v2 = addProd v1 v2 0

addProd :: [Int64] -> [Int64] -> Int64 -> Int64
addProd v1 v2 acc =
  case v1 of
    [] -> acc
    v : vs -> case v2 of
      [] -> acc
      w : ws -> addProd vs ws (acc + v * w)

splitColumn :: [[a]] -> Maybe ([a], [[a]])
splitColumn [] = Just ([], [])
splitColumn ([] : _) = Nothing
splitColumn ((x : xs) : rows) =
  case splitColumn rows of
    Nothing -> Nothing
    Just (col, rest) -> Just (x : col, xs : rest)

transpose :: [[a]] -> [[a]]
transpose [] = []
transpose rows =
  case splitColumn rows of
    Nothing -> []
    Just (col, rest) -> col : transpose rest

m1 :: Int64 -> [[Int64]]
m1 size = replicate (fromIntegral size) (enumFromTo 1 size)

renderMatrix :: [[Int64]] -> BS.ByteString
renderMatrix m =
  case m of
    [] -> ""
    row : rows -> renderRow row <> "\n" <> renderMatrix rows

renderRow :: [Int64] -> BS.ByteString
renderRow row =
  case row of
    [] -> ""
    x : xs -> BS.pack (show x) <> " " <> renderRow xs

main :: IO ()
main = do
  args <- getArgs
  let n = case args of
          [] -> defaultInput
          (input : _) -> read input
  BS.putStr (renderMatrix (multMatricesTr (m1 n) (transpose (m1 n))))
