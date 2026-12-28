import Dilate2612
/- Adapted from TrureTuring DesignatedSummandEtaDissection.lean,
6ee3379567ac4e527340b740fc717b75dc995b30, Apache-2.0. -/
namespace OddCount
open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology
open D5.S3.Arith.ModularForms.DesignatedSummandEtaDissection
open D5.S3.Combinatorics.PowerSeries.DilatedEulerProduct
open D5.S3.Combinatorics.Partitions.DesignatedSummands
open D5.S3.Combinatorics.PowerSeries.DyadicDilation
section ReciprocalDissection


private theorem from_mul_unit {R : Type*} [CommRing R] {p : R} {a b : Rˣ}
    (h : p * ↑a = (b : R)) : p = (↑(b/a) : R) := by
  rw [← mul_one p, ← a.mul_inv, ← mul_assoc, h]
  rfl

private noncomputable def Hu {R : Type*} [CommRing R] : (PowerSeries R)ˣ :=
  (etaUnit 1 (by decide))*(etaUnit 2 (by decide))*(etaUnit 3 (by decide))/(etaUnit 6 (by decide))

end ReciprocalDissection
section SquareDissection


private local instance : TopologicalSpace ℤ := ⊥
private local instance : DiscreteTopology ℤ := ⟨rfl⟩

private noncomputable def finEta (d N : ℕ) : (PowerSeries ℤ) :=
  ∏ i ∈ range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (d * (i+1)))

private noncomputable def finOdd (d N : ℕ) : (PowerSeries ℤ) :=
  ∏ i ∈ range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (d*(2*i+1)))

private theorem finEta_split (d N : ℕ) :
    finEta d (2*N) = finEta (2*d) N * finOdd d N := by
  induction N with
  | zero => simp [finEta,finOdd]
  | succ n ih =>
    unfold finEta finOdd at *
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ,prod_range_succ]
    rw [show d*(2*n+1+1) = 2*d*(n+1) by ring]
    ring

private theorem sign_X_pow (n : ℕ) : (PowerSeries.rescale (-1 : ℤ)) ((PowerSeries.X : PowerSeries ℤ)^n) = C ((-1 : ℤ)^n)*(PowerSeries.X : PowerSeries ℤ)^n := by
  rw [map_pow, rescale_X, mul_pow, map_pow]

private theorem sign_X_pow_even {n : ℕ} (hn : Even n) : (PowerSeries.rescale (-1 : ℤ)) ((PowerSeries.X : PowerSeries ℤ)^n) = (PowerSeries.X : PowerSeries ℤ)^n := by
  rw [sign_X_pow, hn.neg_one_pow, map_one, one_mul]

private theorem sign_X_pow_odd {n : ℕ} (hn : Odd n) : (PowerSeries.rescale (-1 : ℤ)) ((PowerSeries.X : PowerSeries ℤ)^n) = -((PowerSeries.X : PowerSeries ℤ)^n) := by
  rw [sign_X_pow, hn.neg_one_pow, map_neg, map_one, neg_one_mul]

private theorem finEta_sign_even (d N : ℕ) : (PowerSeries.rescale (-1 : ℤ)) (finEta (2*d) N) = finEta (2*d) N := by
  simp only [finEta, map_prod, map_sub, map_one]
  apply prod_congr rfl
  intro i _
  rw [sign_X_pow_even (by use d*(i+1); ring)]

private theorem finOdd_sign (d N : ℕ) (hd : Odd d) :
    finOdd d N * (PowerSeries.rescale (-1 : ℤ)) (finOdd d N) = finOdd (2*d) N := by
  simp only [finOdd, map_prod, map_sub, map_one, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [sign_X_pow_odd (hd.mul ⟨i, by rfl⟩), show (2*d)*(2*i+1)=d*(2*i+1)*2 by ring, pow_mul]
  ring

private theorem finEta_pair (d N : ℕ) (hd : Odd d) :
    (finEta d (2*N) * (PowerSeries.rescale (-1 : ℤ)) (finEta d (2*N))) * finEta (4*d) N =
      finEta (2*d) N ^ 2 * finEta (2*d) (2*N) := by
  rw [finEta_split d, map_mul, finEta_sign_even, finEta_split (2*d)]
  have h := finOdd_sign d N hd
  calc
    _ = (finEta (2*d) N)^2 * (finOdd d N * (PowerSeries.rescale (-1 : ℤ)) (finOdd d N)) * finEta (4*d) N := by ring
    _ = _ := by rw [h, show 2*(2*d)=4*d by ring]; ring

private theorem continuous_sign : Continuous (fun p : (PowerSeries ℤ) => (PowerSeries.rescale (-1 : ℤ)) p) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2
  intro n
  simp only [coeff_rescale]
  exact tendsto_const_nhds.mul
    (PowerSeries.WithPiTopology.continuous_coeff ℤ n).continuousAt

private theorem euler_pair_odd (d : ℕ) (hd : d ≠ 0) (ho : Odd d) :
    ((euler d hd : (PowerSeries ℤ)) * (PowerSeries.rescale (-1 : ℤ)) (euler d hd)) * euler (4*d) (by positivity) =
      (euler (2*d) (by positivity) : (PowerSeries ℤ))^3 := by
  have h := (euler_tendsto (R := ℤ) d hd).comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id)
  have hg := (euler_tendsto (R := ℤ) (2*d) (by positivity))
  have h4 := euler_tendsto (R := ℤ) (4*d) (by positivity)
  have hl := (h.mul (continuous_sign.continuousAt.tendsto.comp h)).mul h4
  change Tendsto (fun N => (finEta d (2*N) * (PowerSeries.rescale (-1 : ℤ)) (finEta d (2*N))) * finEta (4*d) N) atTop _ at hl
  simp only [finEta_pair d _ ho] at hl
  have hr := (hg.pow 2).mul (hg.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id))
  simpa only [← pow_succ] using tendsto_nhds_unique hl hr

private theorem rescale_even {R : Type*} [CommRing R] (d : ℕ) (hd : d ≠ 0) (he : Even d)
    (p : PowerSeries R) : rescale (-1 : R) (expand d hd p) = expand d hd p := by
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · obtain ⟨t,rfl⟩ := h
    rw [(he.mul_right t).neg_one_pow, one_mul]
  · rw [mul_zero]

private theorem sign_eta_even (d : ℕ) (hd : d ≠ 0) (he : Even d) :
    Units.map (PowerSeries.rescale (-1 : ℤ)).toMonoidHom (etaUnit d hd) = etaUnit d hd := by
  apply Units.ext
  exact rescale_even d hd he _

private theorem sign_eta_odd (d : ℕ) (hd : d ≠ 0) (ho : Odd d) :
    Units.map (PowerSeries.rescale (-1 : ℤ)).toMonoidHom (etaUnit d hd) =
      etaUnit (2*d) (by positivity)^3 / (etaUnit d hd * etaUnit (4*d) (by positivity)) := by
  have hh := euler_pair_odd d hd ho
  apply Units.ext
  apply from_mul_unit (R := (PowerSeries ℤ)) (a := etaUnit d hd * etaUnit (4*d) (by positivity))
    (b := etaUnit (2*d) (by positivity)^3)
  change (PowerSeries.rescale (-1 : ℤ)) (euler d hd) * (euler d hd * euler (4*d) (by positivity)) =
    (euler (2*d) (by positivity) : (PowerSeries ℤ))^3
  rw [← mul_left_comm (euler d hd), ← mul_assoc]
  exact hh

private noncomputable def Nu : (PowerSeries ℤ)ˣ := (etaUnit (R := ℤ) 2 (by decide))*(etaUnit (R := ℤ) 6 (by decide))/((etaUnit (R := ℤ) 1 (by decide))^5*(etaUnit (R := ℤ) 3 (by decide)))
private noncomputable def N : (PowerSeries ℤ) := ↑Nu

private theorem H_norm :
    ((H : (PowerSeries ℤ)) * (PowerSeries.rescale (-1 : ℤ)) H) * expand 2 (by decide) N = 1 := by
  change (↑(Hu (R := ℤ)) : (PowerSeries ℤ)) * (PowerSeries.rescale (-1 : ℤ)).toMonoidHom ↑(Hu (R := ℤ)) *
    (expand 2 (by decide) (R := ℤ)).toMonoidHom ↑Nu = ↑(1 : (PowerSeries ℤ)ˣ)
  simp only [← Units.coe_map, ← Units.val_mul]
  congr 1
  unfold Hu Nu
  simp only [map_div, map_mul, map_pow, expand_eta, Nat.reduceMul,
    sign_eta_odd 1 (by decide) (by decide), sign_eta_odd 3 (by decide) (by decide),
    sign_eta_even 2 (by decide) (by decide), sign_eta_even 6 (by decide) (by decide),
    Nat.reduceMul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]
  abel


theorem G_sign : reduce 4 G = reduce 4 ((PowerSeries.rescale (-1 : ℤ)) H) := by
  have hn : (F : (PowerSeries ℤ)) = expand 2 (by decide) N * (PowerSeries.rescale (-1 : ℤ)) H := by
    calc
      _ = F * ((H * (PowerSeries.rescale (-1 : ℤ)) H) * expand 2 (by decide) N) := by rw [H_norm, mul_one]
      _ = (F * H) * (expand 2 (by decide) N * (PowerSeries.rescale (-1 : ℤ)) H) := by ring
      _ = _ := by rw [FH, one_mul]
  let g := reduce 4
  let gu := Units.map g.toMonoidHom
  have lift_eta (d : ℕ) (hd : d ≠ 0) :
      gu (etaUnit d hd)^4 = gu (etaUnit (2*d) (by positivity))^2 := by
    apply Units.ext
    change (g (euler d hd))^4 = (g (euler (2*d) (by positivity)))^2
    have h := reduce_lift (euler d hd) 1 0
    change reduce 4 ((euler d hd : (PowerSeries ℤ))^4) = reduce 4 (expand 2 (by decide) ((euler d hd : (PowerSeries ℤ))^2)) at h
    have he : expand 2 (by decide) (euler d hd : (PowerSeries ℤ)) = euler (2*d) (by positivity) := by
      exact (expand_mul 2 (by decide) d hd _).symm
    simpa only [map_pow, he, g] using h

  have hunit : reduce 4 (N * H) = 1 := by
    change g.toMonoidHom (↑(Nu * Hu : (PowerSeries ℤ)ˣ)) = (↑(1 : (PowerSeries (ZMod 4))ˣ))
    rw [← Units.coe_map]
    congr 1
    change gu (Nu * Hu) = 1
    simp only [Nu, Hu, map_div, map_mul, map_pow]
    rw [show 5 = 4+1 by decide,pow_succ,lift_eta 1 (by decide)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]
    abel
  rw [odd_eq,hn,mul_right_comm,← map_mul,map_mul]
  unfold reduce at hunit ⊢
  rw [map_expand,hunit,map_one,one_mul]

theorem baseOdd (n : ℕ) : (4 : ℤ) ∣ coeff (4*n+3) G := by
  apply (coeff_reduce_eq_zero 4 _ _).mp
  rw [G_sign,reduce,coeff_map,coeff_rescale,H_support,mul_zero,map_zero]
end SquareDissection
end OddCount
