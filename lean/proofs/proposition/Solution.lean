-- trureturing-ref: 6ee3379567ac4e527340b740fc717b75dc995b30
import Target
import Initial
import Val2610
import Sharp2610
import Model2616
import Sign2611
import Progression
open OddCount
open PowerSeries YaqubiMirzavaziri62
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem assemble (start : prefixEq 7 G (PowerSeries.mk oddInitial))
    (four : ∀ k n : ℕ, 0 < k → 4 ∣ k → 2 ^ padicValNat 2 k ∣ B k (4*n+3))
    (one : ∀ k n : ℕ, k % 8 = 1 → 4 ∣ B k (4*n+3))
    (two : ∀ k n : ℕ, k % 8 = 2 → 4 ∣ B k (4*n+3))
    (five : ∀ k n : ℕ, k % 8 = 5 → 2 ∣ B k (4*n+3))
    (six : ∀ k n : ℕ, k % 8 = 6 → 8 ∣ B k (4*n+3)) :
    wishpool_target_prop := by
  intro k hk e
  obtain ⟨a,b,c,d,f,g⟩ := classes start hk
  constructor
  · intro hall
    have bound := (padicValNat_dvd_iff_le (p := 2) (A3_ne_zero start hk)).mp
      (show 2^e ∣ B k 3 from hall 0)
    split_ifs with h1 h6
    · by_cases h : k % 16 = 1
      · rw [f h] at bound
        exact bound
      by_contra! gt
      exact miss8 start k (by omega) ((pow_dvd_pow 2 (show 3 ≤ e by omega)).trans (hall 1))
    · by_cases h : k % 16 = 6
      · rw [g h] at bound
        exact bound
      by_contra! gt
      exact miss16 start k (by omega) ((pow_dvd_pow 2 (show 4 ≤ e by omega)).trans (hall 1))
    · exact bound
  · intro he n
    apply (pow_dvd_pow 2 he).trans
    split_ifs with h1 h6
    · exact one k n h1
    · exact six k n h6
    by_cases h : k % 4 = 0
    · rw [a h]
      exact four k n hk (by omega)
    by_cases h2 : k % 8 = 2
    · rw [b h2]
      exact two k n h2
    by_cases h5 : k % 8 = 5
    · rw [c h5]
      exact five k n h5
    rw [d (by omega),pow_zero]
    exact one_dvd _
open D5.S3.Combinatorics.Partitions.DesignatedSummands
open D5.S3.Arith.ModularForms.DesignatedSummandEtaDissection
theorem wishpool_solution : wishpool_target_prop :=
  assemble startG all4 (all1 baseOdd) (all2 (twoBase H E W odd_square W_support))
    (all5 baseOdd) (all6 (sixBase F H E W FH odd_eq odd_square W_support))
