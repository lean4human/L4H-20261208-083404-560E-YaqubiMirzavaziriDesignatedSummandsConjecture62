import Mathlib.RingTheory.PowerSeries.Inverse
import FactorSplit
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
/- Adapted from D5/S3/Arith/ModularForms/DesignatedSummandCongruence.lean
at TrureTuring 6ee3379567ac4e527340b740fc717b75dc995b30 (Apache-2.0). -/
namespace OddCount
open PowerSeries Finset
def prefixEq {R : Type*} [CommRing R] (d : ℕ) (p q : PowerSeries R) : Prop :=
  ∀ n ≤ d, coeff n p = coeff n q

theorem prefix_eq_trunc {R : Type*} [CommRing R] (d : ℕ) (p q : PowerSeries R) :
    prefixEq d p q ↔ trunc (d + 1) p = trunc (d + 1) q := by
  unfold prefixEq
  constructor
  · intro h
    ext n
    by_cases hn : n < d + 1
    · simpa only [coeff_trunc, ite_eq_left hn] using h n (Nat.lt_succ_iff.mp hn)
    · simp only [coeff_trunc, ite_eq_right hn]
  · intro h n hn
    simpa only [coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hn)] using
      congrArg (fun f => Polynomial.coeff f n) h

theorem prefix_mul {R : Type*} [CommRing R] {d : ℕ} {p q u v : PowerSeries R}
    (hp : prefixEq d p q) (hu : prefixEq d u v) : prefixEq d (p * u) (q * v) := by
  apply (prefix_eq_trunc _ _ _).2
  rw [← trunc_trunc_mul_trunc p u, ← trunc_trunc_mul_trunc q v,
    (prefix_eq_trunc _ _ _).1 hp, (prefix_eq_trunc _ _ _).1 hu]

theorem prefix_pow {R : Type*} [CommRing R] {d : ℕ} {p q : PowerSeries R}
    (h : prefixEq d p q) (k : ℕ) : prefixEq d (p ^ k) (q ^ k) := by
  apply (prefix_eq_trunc _ _ _).2
  rw [← trunc_trunc_pow p (d + 1) k, ← trunc_trunc_pow q (d + 1) k,
    (prefix_eq_trunc _ _ _).1 h]

theorem prefix_cancel {R : Type*} [CommRing R] {d : ℕ} {p q u : PowerSeries R}
    (hu : constantCoeff u = 1) (h : prefixEq d (p * u) (q * u)) : prefixEq d p q := by
  have hInv : prefixEq d (invOfUnit u 1) (invOfUnit u 1) := fun _ _ => rfl
  simpa only [mul_assoc, mul_invOfUnit u 1 hu, mul_one] using prefix_mul h hInv

def convolution {R : Type*} [CommRing R] (p q : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n+1), p j * q (n-j)

theorem series_convolution {R : Type*} [CommRing R] (p q : ℕ → R) :
    (PowerSeries.mk p) * (PowerSeries.mk q) = PowerSeries.mk (convolution p q) := by
  ext n
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convolution]

def oddInitial (n : ℕ) : ℤ := [1,1,2,4,5,8,12,16][n]!
theorem formula3 (g : PowerSeries ℤ) (h : prefixEq 7 g (PowerSeries.mk oddInitial)) (k : ℕ) :
    2 * coeff 2 (g^k) = (k : ℤ) * ((k : ℤ) + 3) ∧
    6 * coeff 3 (g^k) = (k : ℤ) * ((k : ℤ) + 2) * ((k : ℤ) + 7) := by
  have hcoeff (n : ℕ) (hn : n ≤ 7) : coeff n g = oddInitial n := by
    rw [h n hn,coeff_mk]
  have hconst : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff,hcoeff 0 (by decide)]
    rfl
  have hc1 (j : ℕ) : coeff 1 (g^j) = (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih => simp [pow_succ, coeff_one_mul, ih, hconst, hcoeff 1 (by decide), oddInitial]
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : constantCoeff (g^k) = 1 := by simp [hconst]
    have h0' : coeff 0 (g^k) = 1 := by simpa using h0
    have hr2 : coeff 2 (g^(k+1)) =
        2 + (k : ℤ) + coeff 2 (g^k) := by
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [sum_range_succ, hc1, h0', hcoeff 1 (by decide), hcoeff 2 (by decide),
        hconst, oddInitial]
    have hr3 : coeff 3 (g^(k+1)) =
        4 + 2*(k : ℤ) + coeff 2 (g^k) + coeff 3 (g^k) := by
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [sum_range_succ, hc1, h0', hcoeff 1 (by decide), hcoeff 2 (by decide),
        hcoeff 3 (by decide), hconst, oddInitial]
      ring
    push_cast
    rw [hr2, hr3]
    constructor
    · nlinarith only [ih.1]
    · linear_combination ih.2 + 3 * ih.1
end OddCount
