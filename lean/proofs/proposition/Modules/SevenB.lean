import Prefix
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
namespace OddCount
open PowerSeries
theorem seven (p : PowerSeries (ZMod 16))
    (h1 : prefixEq 7 p (PowerSeries.mk (fun n => ([1,1,2,4,5,8,12,0] : List (ZMod 16))[n]!)))
    (k : ℕ) (hk : k % 16 = 9 ∨ k % 16 = 14) :
    coeff 7 (p ^ k) = (if k % 16 = 14 then 8 else if k % 32 = 9 then 4 else 12) := by
  let v2 (n : ℕ) : ZMod 16 := [1, 2, 5, 12, 6, 10, 12, 0][n]!
  have h2 : prefixEq 7 (p^2) (PowerSeries.mk v2) := by
    change prefixEq 7 (p^(1+1)) (PowerSeries.mk v2)
    rw [pow_add p 1 1,pow_one]
    intro n hn
    rw [prefix_mul h1 h1 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v4 (n : ℕ) : ZMod 16 := [1, 4, 14, 12, 5, 4, 12, 4][n]!
  have h4 : prefixEq 7 (p^4) (PowerSeries.mk v4) := by
    change prefixEq 7 (p^(2+2)) (PowerSeries.mk v4)
    rw [pow_add p 2 2]
    intro n hn
    rw [prefix_mul h2 h2 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v8 (n : ℕ) : ZMod 16 := [1, 8, 12, 8, 14, 0, 4, 0][n]!
  have h8 : prefixEq 7 (p^8) (PowerSeries.mk v8) := by
    change prefixEq 7 (p^(4+4)) (PowerSeries.mk v8)
    rw [pow_add p 4 4]
    intro n hn
    rw [prefix_mul h4 h4 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v16 (n : ℕ) : ZMod 16 := [1, 0, 8, 0, 12, 0, 8, 0][n]!
  have h16 : prefixEq 7 (p^16) (PowerSeries.mk v16) := by
    change prefixEq 7 (p^(8+8)) (PowerSeries.mk v16)
    rw [pow_add p 8 8]
    intro n hn
    rw [prefix_mul h8 h8 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v32 (n : ℕ) : ZMod 16 := [1, 0, 0, 0, 8, 0, 0, 0][n]!
  have h32 : prefixEq 7 (p^32) (PowerSeries.mk v32) := by
    change prefixEq 7 (p^(16+16)) (PowerSeries.mk v32)
    rw [pow_add p 16 16]
    intro n hn
    rw [prefix_mul h16 h16 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v64 (n : ℕ) : ZMod 16 := [1, 0, 0, 0, 0, 0, 0, 0][n]!
  have h64 : prefixEq 7 (p^64) (PowerSeries.mk v64) := by
    change prefixEq 7 (p^(32+32)) (PowerSeries.mk v64)
    rw [pow_add p 32 32]
    intro n hn
    rw [prefix_mul h32 h32 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v9 (n : ℕ) : ZMod 16 := [1, 9, 6, 8, 3, 14, 8, 4][n]!
  have h9 : prefixEq 7 (p^9) (PowerSeries.mk v9) := by
    change prefixEq 7 (p^(8+1)) (PowerSeries.mk v9)
    rw [pow_add p 8 1,pow_one]
    intro n hn
    rw [prefix_mul h8 h1 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v10 (n : ℕ) : ZMod 16 := [1, 10, 1, 4, 0, 14, 14, 8][n]!
  have h10 : prefixEq 7 (p^10) (PowerSeries.mk v10) := by
    change prefixEq 7 (p^(8+2)) (PowerSeries.mk v10)
    rw [pow_add p 8 2]
    intro n hn
    rw [prefix_mul h8 h2 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v14 (n : ℕ) : ZMod 16 := [1, 14, 7, 0, 11, 8, 15, 8][n]!
  have h14 : prefixEq 7 (p^14) (PowerSeries.mk v14) := by
    change prefixEq 7 (p^(10+4)) (PowerSeries.mk v14)
    rw [pow_add p 10 4]
    intro n hn
    rw [prefix_mul h10 h4 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v25 (n : ℕ) : ZMod 16 := [1, 9, 14, 0, 15, 10, 0, 12][n]!
  have h25 : prefixEq 7 (p^25) (PowerSeries.mk v25) := by
    change prefixEq 7 (p^(16+9)) (PowerSeries.mk v25)
    rw [pow_add p 16 9]
    intro n hn
    rw [prefix_mul h16 h9 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v30 (n : ℕ) : ZMod 16 := [1, 14, 15, 0, 15, 0, 3, 8][n]!
  have h30 : prefixEq 7 (p^30) (PowerSeries.mk v30) := by
    change prefixEq 7 (p^(16+14)) (PowerSeries.mk v30)
    rw [pow_add p 16 14]
    intro n hn
    rw [prefix_mul h16 h14 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v41 (n : ℕ) : ZMod 16 := [1, 9, 6, 8, 11, 6, 8, 4][n]!
  have h41 : prefixEq 7 (p^41) (PowerSeries.mk v41) := by
    change prefixEq 7 (p^(32+9)) (PowerSeries.mk v41)
    rw [pow_add p 32 9]
    intro n hn
    rw [prefix_mul h32 h9 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v46 (n : ℕ) : ZMod 16 := [1, 14, 7, 0, 3, 8, 7, 8][n]!
  have h46 : prefixEq 7 (p^46) (PowerSeries.mk v46) := by
    change prefixEq 7 (p^(32+14)) (PowerSeries.mk v46)
    rw [pow_add p 32 14]
    intro n hn
    rw [prefix_mul h32 h14 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v57 (n : ℕ) : ZMod 16 := [1, 9, 14, 0, 7, 2, 0, 12][n]!
  have h57 : prefixEq 7 (p^57) (PowerSeries.mk v57) := by
    change prefixEq 7 (p^(32+25)) (PowerSeries.mk v57)
    rw [pow_add p 32 25]
    intro n hn
    rw [prefix_mul h32 h25 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  let v62 (n : ℕ) : ZMod 16 := [1, 14, 15, 0, 7, 0, 11, 8][n]!
  have h62 : prefixEq 7 (p^62) (PowerSeries.mk v62) := by
    change prefixEq 7 (p^(32+30)) (PowerSeries.mk v62)
    rw [pow_add p 32 30]
    intro n hn
    rw [prefix_mul h32 h30 n hn,series_convolution,coeff_mk,coeff_mk]
    interval_cases n <;> decide
  have ht : prefixEq 7 (p^64) 1 := by
    intro n hn
    rw [h64 n hn,coeff_mk,coeff_one]
    interval_cases n <;> decide
  have hs : prefixEq 7 (p^(k%64)) (p^(k%64)) := fun _ _ => rfl
  have he := prefix_mul (prefix_pow ht (k/64)) hs 7 (by decide)
  rw [← pow_mul,← pow_add,Nat.div_add_mod,one_pow,one_mul] at he
  rw [he]
  by_cases m9 : k % 64 = 9
  · rw [m9,h9 7 (by decide),coeff_mk,show k % 16 = 9 by omega,show k % 32 = 9 by omega]
    decide
  by_cases m14 : k % 64 = 14
  · rw [m14,h14 7 (by decide),coeff_mk,show k % 16 = 14 by omega,show k % 32 = 14 by omega]
    decide
  by_cases m25 : k % 64 = 25
  · rw [m25,h25 7 (by decide),coeff_mk,show k % 16 = 9 by omega,show k % 32 = 25 by omega]
    decide
  by_cases m30 : k % 64 = 30
  · rw [m30,h30 7 (by decide),coeff_mk,show k % 16 = 14 by omega,show k % 32 = 30 by omega]
    decide
  by_cases m41 : k % 64 = 41
  · rw [m41,h41 7 (by decide),coeff_mk,show k % 16 = 9 by omega,show k % 32 = 9 by omega]
    decide
  by_cases m46 : k % 64 = 46
  · rw [m46,h46 7 (by decide),coeff_mk,show k % 16 = 14 by omega,show k % 32 = 14 by omega]
    decide
  by_cases m57 : k % 64 = 57
  · rw [m57,h57 7 (by decide),coeff_mk,show k % 16 = 9 by omega,show k % 32 = 25 by omega]
    decide
  by_cases m62 : k % 64 = 62
  · rw [m62,h62 7 (by decide),coeff_mk,show k % 16 = 14 by omega,show k % 32 = 30 by omega]
    decide
  omega
end OddCount
