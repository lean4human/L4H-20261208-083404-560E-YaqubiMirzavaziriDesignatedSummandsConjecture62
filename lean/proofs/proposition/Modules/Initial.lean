import Prefix
import Plain2612
import Mathlib.Tactic.IntervalCases
/- Adapted from TrureTuring D5/S3/Arith/ModularForms/DesignatedSummandCongruence.lean,
6ee3379567ac4e527340b740fc717b75dc995b30, Apache-2.0. -/
namespace OddCount
open PowerSeries Finset
open D5.S3.Combinatorics.PowerSeries.DilatedEulerProduct
open D5.S3.Combinatorics.Partitions.DesignatedSummands
private theorem le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  by_cases hk : 0 ≤ k
  · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    by_cases hz : k = 0
    · simp [hz]
    · have hmul : 0 ≤ k * (k - 1) := mul_nonneg hk (by omega)
      exact_mod_cast (show (k.natAbs : ℤ) ≤ (pentagonal k : ℤ) by rw [habs]; nlinarith)
  · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
    have hmul : 0 ≤ (-k) * (-k - 1) := mul_nonneg (by omega) (by omega)
    exact_mod_cast (show (k.natAbs : ℤ) ≤ (pentagonal k : ℤ) by rw [habs]; nlinarith)

private theorem F_mul_den :
    (F : PowerSeries ℤ) * (euler 1 (by decide) * euler 2 (by decide) * euler 3 (by decide)) =
      euler 6 (by decide) := by
  let D : PowerSeries ℤ := euler 1 (by decide) * euler 2 (by decide) * euler 3 (by decide)
  have hu : D * invOfUnit D 1 = 1 := mul_invOfUnit D 1 (by simp [D, euler_const])
  change (euler 6 (by decide) * invOfUnit D 1) * D = _
  rw [mul_assoc, mul_comm (invOfUnit D 1), hu, mul_one]

theorem startG : prefixEq 7 G (PowerSeries.mk oddInitial) := by
  let initial (n : ℕ) : ℤ := [1, 1, 3, 5, 10, 15, 28, 41][n]!
  let pent (n : ℕ) : ℤ := [1, -1, -1, 0, 0, 1, 0, 1][n]!
  have hPent (n : ℕ) (hn : n ≤ 7) : coeff n (pentagonalSeries ℤ) = pent n := by
    have hzero {i : ℕ} (hi : i ≤ 7)
        (h : ∀ k : ℤ, -7 ≤ k → k ≤ 7 → pentagonal k ≠ i) :
        coeff i (pentagonalSeries ℤ) = 0 := by
      apply coeff_pentagonalSeries_eq_zero
      rintro ⟨k, hk⟩
      have hbound := le_pentagonal k
      rw [hk] at hbound
      exact h k (by omega) (by omega) hk
    interval_cases n
    · exact (coeff_pentagonalSeries_pentagonal ℤ 0).trans (by decide)
    · exact (coeff_pentagonalSeries_pentagonal ℤ 1).trans (by decide)
    · change coeff (pentagonal (-1)) (pentagonalSeries ℤ) = -1
      rw [coeff_pentagonalSeries_pentagonal]
      decide
    · apply hzero (i := 3) (by decide)
      intro k hl hu
      interval_cases k <;> decide
    · apply hzero (i := 4) (by decide)
      intro k hl hu
      interval_cases k <;> decide
    · exact (coeff_pentagonalSeries_pentagonal ℤ 2).trans (by decide)
    · apply hzero (i := 6) (by decide)
      intro k hl hu
      interval_cases k <;> decide
    · change coeff (pentagonal (-2)) (pentagonalSeries ℤ) = 1
      rw [coeff_pentagonalSeries_pentagonal]
      decide
  let eulerPrefix (d n : ℕ) : ℤ := if d ∣ n then pent (n / d) else 0
  have hEuler (d : ℕ) (hd : d ≠ 0) :
      prefixEq 7 (euler d hd : PowerSeries ℤ) (PowerSeries.mk (eulerPrefix d)) := by
    intro n hn
    simp only [euler, coeff_expand, coeff_mk, eulerPrefix]
    split_ifs
    · exact hPent (n / d) ((Nat.div_le_self _ _).trans hn)
    · rfl
  have hF : prefixEq 7 (F : PowerSeries ℤ) (PowerSeries.mk initial) := by
    apply prefix_cancel (u := euler 1 (by decide) * euler 2 (by decide) * euler 3 (by decide))
    · simp [euler_const]
    rw [F_mul_den]
    have hDen := prefix_mul (prefix_mul (hEuler 1 (by decide)) (hEuler 2 (by decide)))
      (hEuler 3 (by decide))
    intro n hn
    rw [hEuler 6 (by decide) n hn, (prefix_mul (fun _ _ => rfl : prefixEq 7 (PowerSeries.mk initial)
      (PowerSeries.mk initial)) hDen) n hn]
    simp only [series_convolution, coeff_mk]
    interval_cases n <;> decide
  have eq : G * expand 2 (by decide) F = (F : PowerSeries ℤ) := by
    have h := split (tendsto_expand_discrete 2 (by decide))
    rw [full_eq] at h
    exact h.symm
  let copy := fun n : ℕ => if 2 ∣ n then initial (n / 2) else 0
  have hc : prefixEq 7 (expand 2 (by decide) (F : PowerSeries ℤ)) (PowerSeries.mk copy) := by
    intro n hn
    simp only [coeff_expand,coeff_mk,copy]
    split
    · rw [hF _ ((Nat.div_le_self n 2).trans hn),coeff_mk]
    · rfl
  apply prefix_cancel (u := expand 2 (by decide) (F : PowerSeries ℤ))
  · simp [F_const]
  rw [eq]
  intro n hn
  rw [hF n hn,prefix_mul (fun _ _ => rfl : prefixEq 7 (PowerSeries.mk oddInitial)
    (PowerSeries.mk oddInitial)) hc n hn,series_convolution,coeff_mk,coeff_mk]
  interval_cases n <;> decide
theorem Bthree (k : ℕ) :
    6 * YaqubiMirzavaziri62.B k 3 = k * (k+2) * (k+7) := by
  have h := (formula3 G startG k).2
  rw [← Bcoeff] at h
  exact_mod_cast h
end OddCount
