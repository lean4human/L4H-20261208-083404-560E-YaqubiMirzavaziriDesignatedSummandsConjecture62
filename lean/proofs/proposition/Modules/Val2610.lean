import Prefix
import Mathlib.Tactic.NormNum
namespace OddCount
open YaqubiMirzavaziri62
/- Valuation helpers adapted from TrureTuring DesignatedSummandCongruence.lean,
6ee3379567ac4e527340b740fc717b75dc995b30, Apache-2.0. -/
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (start : prefixEq 7 G (PowerSeries.mk oddInitial))
include start
theorem three (k : ℕ) : 6 * B k 3 = k*(k+2)*(k+7) := by
  have h := (formula3 G start k).2
  rw [← Bcoeff] at h
  exact_mod_cast h
theorem A3_ne_zero {k : ℕ} (hk : 0 < k) : B k 3 ≠ 0 := by
  intro he
  have h := three start k
  rw [he, mul_zero] at h
  have hh : 0 < k*(k+2)*(k+7) := by positivity
  omega

omit start in
private theorem val_exact {k e : ℕ} (hk : k ≠ 0)
    (h : 2^e ∣ k) (h' : ¬ 2^(e+1) ∣ k) :
    padicValNat 2 k = e := by
  rw [padicValNat_dvd_iff_le hk] at h h'
  omega

theorem A3_valuation {k : ℕ} (hk : 0 < k) :
    1 + padicValNat 2 (B k 3) = padicValNat 2 k + padicValNat 2 (k+2) + padicValNat 2 (k+7) := by
  have h := congrArg (padicValNat 2) (three start k)
  rw [padicValNat.mul (by decide) (A3_ne_zero start hk),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul hk.ne' (by positivity),
    val_exact (k := 6) (e := 1) (by decide) (by decide) (by decide)] at h
  exact h

theorem classes {k : ℕ} (hk : 0 < k) :
    (k % 4 = 0 → padicValNat 2 (B k 3) = padicValNat 2 k) ∧
    (k % 8 = 2 → padicValNat 2 (B k 3) = 2) ∧
    (k % 8 = 5 → padicValNat 2 (B k 3) = 1) ∧
    (k % 4 = 3 → padicValNat 2 (B k 3) = 0) ∧
    (k % 16 = 1 → padicValNat 2 (B k 3) = 2) ∧
    (k % 16 = 6 → padicValNat 2 (B k 3) = 3) := by
  have h := A3_valuation start hk
  constructor
  · intro hr
    have : padicValNat 2 (k+2) = 1 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    have : padicValNat 2 (k+7) = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    omega
  constructor
  · intro hr
    have : padicValNat 2 k = 1 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    have : padicValNat 2 (k+2) = 2 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    have : padicValNat 2 (k+7) = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    omega
  constructor
  · intro hr
    have : padicValNat 2 k = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    have : padicValNat 2 (k+2) = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    have : padicValNat 2 (k+7) = 2 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    omega
  constructor
  · intro hr
    have : padicValNat 2 k = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    have : padicValNat 2 (k+2) = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    have : padicValNat 2 (k+7) = 1 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    omega
  constructor
  · intro hr
    have : padicValNat 2 k = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    have : padicValNat 2 (k+2) = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    have : padicValNat 2 (k+7) = 3 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    omega
  · intro hr
    have : padicValNat 2 k = 1 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    have : padicValNat 2 (k+2) = 3 := val_exact (by omega) (by norm_num; omega) (by norm_num; omega)
    have : padicValNat 2 (k+7) = 0 := val_exact (by omega) (by norm_num) (by norm_num; omega)
    omega
end OddCount
