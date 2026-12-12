module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.HilbertGalois.Carayol.CarayolThetaNullFamily
import Lib.HilbertGalois.Carayol.CarayolExpandingNorm
import Lib.HilbertGalois.Carayol.CarayolRiemannRelation
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Mathlib.RingTheory.PiTensorProduct

/-!
# Peak valuation charts, nonvanishing indices, and regular bicharacter and Riemann coefficients

Applies `carayol_exists_peak_valuation` (for `3 ≤ r`) along the good-reduction arcs of `M` to prove:
* `CarayolIsNonvanishingIndex` (`o, -o, s - o` nonvanishing at every point `t : M.left`),
* regular bicharacter cocycles on open neighborhoods of every point of `M` (cf.
  `Lib.Shimura.ThetaModuli.FamilyFromPoints`),
* regular Riemann coefficients on open neighborhoods of every point of `M`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

private lemma val_eq_one_of_pow_eq_one {v : Valuation ℂ NNReal} {c : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hc : c ^ n = 1) : v c = 1 := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (pow_lt_one₀ zero_le hlt hn).ne (by rw [← map_pow, hc, map_one])
  · exact (one_lt_pow₀ hgt hn).ne' (by rw [← map_pow, hc, map_one])
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma riemannPhase_out_add {V : Type} [New.FinComplexSpace V] {L : Submodule ℤ V}
    {B : New.ThetaTori.LatticeForm L} {x : V} (hx : x ∈ B.dualLattice)
    (a b : CarayolDualTorsion B) :
    B.riemannPhase x ((a + b).out : V) =
      B.riemannPhase x (a.out : V) * B.riemannPhase x (b.out : V) := by
  have hmem : ((a + b).out : V) - ((a.out : V) + (b.out : V)) ∈ L := by
    rw [← Submodule.coe_add, ← Submodule.coe_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mp
      (show (QuotientAddGroup.mk ((a + b).out - (a.out + b.out)) : CarayolDualTorsion B) = 0 by
        simp)
  obtain ⟨m, hm⟩ := hx _ hmem
  have h1 : B.riemannForm x ((a + b).out : V) =
      B.riemannForm x (a.out : V) + B.riemannForm x (b.out : V) + m := by
    rw [← hm, ← map_add, ← map_add, add_sub_cancel]
  simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h1, mul_add, Complex.exp_add,
    mul_comm _ (m : ℂ)]

private lemma carayolThetaCoord_at_dual {V R : Type} [New.FinComplexSpace V] [CommRing R]
    [StarRing R] [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
    (h : New.ThetaTori.IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier)
    {u : V} {t : CarayolDualTorsion B} (hu : u - (t.out : V) ∈ L) (s : CarayolDualTorsion B) :
    carayolThetaCoord (carayolRescaledAction h hodd) θ₀ s u =
      Complex.exp (B u u / 2) * (carayolRescaledAction h hodd).multiplier u *
        B.riemannPhase (F (carayolRescaledBeta B β) (t.out : V)) (s.out : V) *
        carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (t + s) 0 := by
  let h₁ := carayolRescaledAction h hodd
  have _ := h₁.isAppellHumbert
  have _ := New.isPosRiemann_of_re_pos h₁.pos
  have hu_dual : u ∈ B.dualLattice := by
    simpa [sub_add_cancel] using B.dualLattice.add_mem (h₁.isAppellHumbert.le_dualLattice hu) t.out.2
  let x : B.dualLattice := ⟨u, hu_dual⟩
  have hx_mk : QuotientAddGroup.mk x = t := by
    rw [← QuotientAddGroup.out_eq' t, QuotientAddGroup.eq]
    change -u + (t.out : V) ∈ L
    rw [show -u + (t.out : V) = -(u - (t.out : V)) by abel]
    exact L.neg_mem hu
  let y : B.dualLattice := x + s.out
  have hy_mk : QuotientAddGroup.mk y = t + s := by
    rw [QuotientAddGroup.mk_add, hx_mk, QuotientAddGroup.out_eq']
  obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add (L.submoduleOf B.dualLattice).toAddSubgroup y
  have h_fixed : h₁.normShift (l.1 : V) θ₀ = θ₀ :=
    (New.ThetaTori.mem_thetaSpace_iff_normalizedShift.mp hθ₀).2 _
      ((lagrangianLattice_isFullRank_and_selfDual h hΛ).1 l.2)
  obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₁ (carayolRescaledBeta B β) y.2) _ l.2
  have h_phase : B.riemannPhase (F (carayolRescaledBeta B β) y) (l.1 : V) = 1 := by
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp,
      show B.riemannForm (F (carayolRescaledBeta B β) y) (l.1 : V) = m from hm,
      mul_comm _ (m : ℂ)]
  have h_coord_ts : carayolThetaCoord h₁ θ₀ (t + s) = h₁.normShift ((x : V) + (s.out : V)) θ₀ := by
    rw [carayolThetaCoord, show ((t + s).out : V) = (y : V) + (l.1 : V) by
        rw [← hy_mk]; exact congrArg (fun z : B.dualLattice ↦ (z : V)) hl,
      ← one_smul ℂ (h₁.normShift ((y : V) + (l.1 : V)) θ₀), ← h_phase,
      ← h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub,
      h_fixed]
    rfl
  have h_ts : B.thetaShift u (carayolThetaCoord h₁ θ₀ s) =
      (h₁.multiplier u * B.riemannPhase (F (carayolRescaledBeta B β) u) (s.out : V)) •
        carayolThetaCoord h₁ θ₀ (t + s) := by
    rw [show B.thetaShift u (carayolThetaCoord h₁ θ₀ s) =
        h₁.multiplier u • h₁.normShift u (carayolThetaCoord h₁ θ₀ s) by
          simp [New.ThetaTori.normalizedShift, New.ThetaTori.canonicalMultiplier, smul_smul],
      carayolThetaCoord, h₁.isAppellHumbert.normalizedShift_normalizedShift
        h₁.riemannForm_apply_beta_eq_sub, ← h_coord_ts, smul_smul]
  have h_eval := congrFun h_ts 0
  rw [New.thetaShift_apply, Pi.smul_apply, smul_eq_mul, map_zero, neg_zero, add_zero, zero_add]
    at h_eval
  have h_exp : carayolThetaCoord h₁ θ₀ s u =
      Complex.exp (B u u / 2) * (Complex.exp (-(B u u / 2)) * carayolThetaCoord h₁ θ₀ s u) := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  obtain ⟨k, hk⟩ := s.out.2 _ (h.map_mem (carayolRescaledBeta B β) _ hu)
  have h_rp_eq : B.riemannPhase (F (carayolRescaledBeta B β) u) (s.out : V) =
      B.riemannPhase (F (carayolRescaledBeta B β) (t.out : V)) (s.out : V) := by
    have h_u : F (carayolRescaledBeta B β) u =
        F (carayolRescaledBeta B β) (t.out : V) + F (carayolRescaledBeta B β) (u - (t.out : V)) := by
      rw [← map_add, add_sub_cancel]
    have hk' : B.riemannForm (F (carayolRescaledBeta B β) (u - (t.out : V))) (s.out : V) = -k := by
      rw [New.riemannForm_swap, hk]
    have h_rf : B.riemannForm (F (carayolRescaledBeta B β) u) (s.out : V) =
        B.riemannForm (F (carayolRescaledBeta B β) (t.out : V)) (s.out : V) - k := by
      rw [h_u, map_add, LinearMap.add_apply, hk', sub_eq_add_neg]
    simp only [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h_rf]
    rw [show 2 * Real.pi * Complex.I *
        ((B.riemannForm (F (carayolRescaledBeta B β) (t.out : V)) (s.out : V) - k : ℝ) : ℂ) =
        2 * Real.pi * Complex.I *
          (B.riemannForm (F (carayolRescaledBeta B β) (t.out : V)) (s.out : V) : ℂ) +
        (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h_exp, h_eval, h_rp_eq]
  ring

/-- Nonvanishing index predicate on `M` for Carayol level bundles `P : I → LineBundle M J` with
`incl : J → I` (exact Carayol analogue of `New.Variety.IsNonvanishingIndex`). -/
def CarayolIsNonvanishingIndex {J I : Type} [AddCommGroup J] {M : Scheme}
    (incl : J → I) (P : I → New.LineBundle M J) (t : M) (a : J) : Prop :=
  ∀ l k : J, l + k = a → t ∈ (P (incl l)).opens k

/-- **Peak charts along a good-reduction arc**: for `3 ≤ r` and an arc `α : Spec V ⟶ M.left` over a
`CarayolGoodPlace`, every `s : J` admits `o : J` such that `residue ≫ α` lands in `(P (incl l)).opens k`
whenever `l + k ∈ {o, -o, s - o}` (exact Carayol analogue of `UniversalFamily.hasPeakCharts_of_hasGoodReduction`). -/
theorem carayol_arc_peak_charts {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} (hr3 : 3 ≤ r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {J I : Type} [AddCommGroup J] [Fintype J] (incl : J → I)
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    {P : I → New.LineBundle M.left J} (hP : ∀ a : I, (P a).IsLinearSystem)
    {emb : CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw) ⟶ CommRingCat.of ℂ}
    (hemb : ∀ c, emb c = cmEmbAt F d τ₀ (c : cmCompositum F d))
    {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} (hη_over : ηn ≫ M.hom = Spec.map emb)
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    (hα : New.specMap v.valuationSubring.subtype ≫ α = ηn)
    (hmax : (M.hom (α (closedPoint v.valuationSubring))).asIdeal.IsMaximal)
    {z : UpperHalfPlane} {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L}
    {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) (hNT_eq : Nat.card (CarayolDualTorsion B) = N_T)
    (eT : CarayolDualTorsion B ≃+ J)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    (hL₀ : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {θ₀ : carayolTangentSpace F → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction hact hodd).multiplier)
    (hθ₀_ne : θ₀ ≠ 0) (h_nonvan0 : ∃ t : CarayolDualTorsion B, carayolThetaNull (carayolRescaledAction hact hodd) θ₀ t ≠ 0)
    {pt : I → carayolTangentSpace F} (hpt_incl : ∀ t : J, pt (incl t) - (eT.symm t).out.val ∈ L)
    (hcoords : ∀ a : I, (P a).IsHomogeneousCoords ηn fun t : J ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) (pt a)) :
    ∀ s : J, ∃ o : J, ∀ l k : J, l + k = o ∨ l + k = -o ∨ l + k = s - o →
      New.LandsIn (New.specMap (residue v.valuationSubring) ≫ α) ((P (incl l)).opens k) := by
  let R := carayolGoodLocRing D d S_bad r N_T hw
  let ψ : R →+* v.valuationSubring := (Spec.preimage (α ≫ M.hom)).hom
  have hψ_comp : Spec.preimage (α ≫ M.hom) ≫ CommRingCat.ofHom v.valuationSubring.subtype = emb := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    change New.specMap v.valuationSubring.subtype ≫ α ≫ M.hom = Spec.map emb
    rw [← Category.assoc, hα, hη_over]
  let ρ : 𝓞 (cmCompositum F d) →+* v.valuationSubring :=
    ψ.comp (algebraMap (𝓞 (cmCompositum F d)) R)
  have hρ (c : 𝓞 (cmCompositum F d)) : (ρ c : ℂ) = cmEmbAt F d τ₀ (c : cmCompositum F d) := by
    have h1 : v.valuationSubring.subtype (ψ (algebraMap (𝓞 (cmCompositum F d)) R c)) =
        emb (algebraMap (𝓞 (cmCompositum F d)) R c) :=
      congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of ℂ ↦ f _) hψ_comp
    exact h1.trans (hemb _)
  have hm_eq : Ideal.comap ψ (maximalIdeal v.valuationSubring) =
      (M.hom (α (closedPoint v.valuationSubring))).asIdeal := by
    have hspec : Spec.map (Spec.preimage (α ≫ M.hom)) (closedPoint v.valuationSubring) =
        M.hom (α (closedPoint v.valuationSubring)) := by rw [Spec.map_preimage]; rfl
    rw [← hspec]; rfl
  obtain ⟨w, hw_good, hw_comap⟩ := (carayolGoodLocRing_properties hw).2.2.2.1 _ (hm_eq ▸ hmax)
  have hρ_comap : Ideal.comap ρ (maximalIdeal v.valuationSubring) = w.asIdeal := by
    simpa [ρ, Ideal.comap_comap] using hw_comap
  obtain ⟨p, hp, hp_w, hchi, hp_r, hp_NT, hsib, -, -⟩ := hw_good
  have : Fact p.Prime := ⟨hp⟩
  have hu_p : (p : 𝓞 F) ∈ (w.below F).asIdeal := by
    simpa using (New.FinPlace.mem_comap (algebraMap F (cmCompositum F d))
      (w := w) (x := (p : 𝓞 F))).mpr (by simpa using hp_w)
  obtain ⟨b, w', hw'_ne, hp_wE, hp_w', hb_wE, hb_w', hcop⟩ :=
    exists_carayol_split_beta_and_second_prime hchi hu_p hsib rfl
  have hvr : v r = 1 := by
    have hcop_pr : IsCoprime (p : 𝓞 (cmCompositum F d)) (r : 𝓞 (cmCompositum F d)) := by
      simpa using (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hp_r)).map
        (Int.castRingHom (𝓞 (cmCompositum F d)))
    have hr_notMem : (r : 𝓞 (cmCompositum F d)) ∉
        Ideal.comap ρ (maximalIdeal v.valuationSubring) := fun hr_mem ↦ by
      obtain ⟨u₁, u₂, hu⟩ := hcop_pr
      have h1 : (1 : 𝓞 (cmCompositum F d)) ∈ Ideal.comap ρ (maximalIdeal v.valuationSubring) := by
        rw [← hu]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ u₁ (hρ_comap.symm ▸ hp_w))
          (Ideal.mul_mem_left _ u₂ hr_mem)
      exact (Ideal.IsPrime.ne_top (inferInstance :
        (Ideal.comap ρ (maximalIdeal v.valuationSubring)).IsPrime)) ((Ideal.eq_top_iff_one _).mpr h1)
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff] at hr_notMem
    have hr_val : (ρ (r : 𝓞 (cmCompositum F d)) : ℂ) = (r : ℂ) := by
      rw [hρ (r : 𝓞 (cmCompositum F d))]; simp
    exact hr_val ▸ le_antisymm (ρ (r : 𝓞 (cmCompositum F d))).2 (not_lt.mp hr_notMem)
  have hw'_ideal_ne : w'.asIdeal ≠ Ideal.comap ρ (maximalIdeal v.valuationSubring) :=
    fun heq ↦ hw'_ne (w'.ext (by simpa [hρ_comap] using heq))
  obtain ⟨hG₀, hvT⟩ := carayol_hasGoodReduction_of_isFullRank d z B Fcm hFcm hact hρ hp (by omega) hvr
    (hρ_comap.symm ▸ hp_wE) (hρ_comap.symm ▸ hb_wE) hcop hw'_ideal_ne hp_w' hb_w'
    (hNT_eq.symm ▸ hp_NT)
  have hG : New.ThetaTori.HasGoodReduction B (carayolRescaledAction hact hodd).multiplier v r :=
    { (carayolRescaledAction hact hodd).isAmpleType with
      dual_torsion := hG₀.dual_torsion, val_eq_one := hG₀.val_eq_one,
      one_lt := hG₀.one_lt, hasMultiplicativeNorm := hG₀.hasMultiplicativeNorm }
  let _ : Fintype (CarayolDualTorsion B) := Fintype.ofEquiv J eT.symm
  let h₁ := carayolRescaledAction hact hodd
  intro s
  obtain ⟨o', ho'⟩ := carayol_exists_peak_valuation hact hodd hΛ hr3 hG hvT hL₀ hθ₀ hθ₀_ne
    h_nonvan0 (eT.symm s)
  refine ⟨eT o', fun l k hlk ↦ ?_⟩
  let a := incl l
  obtain ⟨i₀, hi₀⟩ := (P a).exists_landsIn α
  let p_val : J → v.valuationSubring := fun j ↦ (P a).transition i₀ j (CommRingCat.of v.valuationSubring) α
  have hη_in : New.LandsIn ηn ((P a).opens i₀) := hα ▸ hi₀.comp _
  have hs_unit : IsUnit (carayolThetaCoord h₁ θ₀ (eT.symm i₀) (pt a)) :=
    ((hcoords a).landsIn_iff_isUnit i₀).mp hη_in
  have h_ne : carayolThetaCoord h₁ θ₀ (eT.symm i₀) (pt a) ≠ 0 := hs_unit.ne_zero
  have hp_eq (j : J) : (p_val j : ℂ) =
      carayolThetaCoord h₁ θ₀ (eT.symm j) (pt a) / carayolThetaCoord h₁ θ₀ (eT.symm i₀) (pt a) := by
    have hreg : (P a).transition i₀ j (CommRingCat.of ℂ) ηn = (p_val j : ℂ) := by
      simpa [p_val, hα] using (hP a).isRegularOn_transition i₀ j
        (CommRingCat.ofHom v.valuationSubring.subtype) α hi₀
    rw [← hreg, (hcoords a).transition_eq_mul_inverse hs_unit j, div_eq_mul_inv, Ring.inverse_eq_inv']
  have h_red : (P a).IsHomogeneousCoords (New.specMap (residue v.valuationSubring) ≫ α)
      fun j ↦ residue v.valuationSubring (p_val j) := by
    have h_val (j : J) : residue v.valuationSubring (p_val j) =
        (P a).transition i₀ j (CommRingCat.of _) (New.specMap (residue v.valuationSubring) ≫ α) :=
      ((hP a).isRegularOn_transition i₀ j (CommRingCat.ofHom (residue v.valuationSubring)) α hi₀).symm
    rw [funext h_val]
    exact (hP a).isHomogeneousCoords_transition (hi₀.comp _)
  have hlk' : eT.symm l + eT.symm k = o' ∨ eT.symm l + eT.symm k = -o' ∨
      eT.symm l + eT.symm k = eT.symm s - o' := by
    rcases hlk with h1 | h1 | h1
    · left; simpa [map_add] using congrArg eT.symm h1
    · right; left; simpa [map_add, map_neg] using congrArg eT.symm h1
    · right; right; simpa [map_add, map_sub] using congrArg eT.symm h1
  have h_law (j : J) : v (carayolThetaCoord h₁ θ₀ (eT.symm j) (pt a)) =
      v (Complex.exp (B (pt a) (pt a) / 2) * h₁.multiplier (pt a)) *
        v (carayolThetaNull h₁ θ₀ (eT.symm l + eT.symm j)) := by
    rw [carayolThetaCoord_at_dual hact hodd hΛ hθ₀ (hpt_incl l) (eT.symm j)]
    have h_card : Nat.card (CarayolDualTorsion B) • ((eT.symm j).out : carayolTangentSpace F) ∈ L := by
      have h0 : (Nat.card (CarayolDualTorsion B) • eT.symm j : CarayolDualTorsion B) = 0 := by
        rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
      rw [← QuotientAddGroup.out_eq' (eT.symm j), ← QuotientAddGroup.mk_nsmul,
        QuotientAddGroup.eq_zero_iff] at h0
      exact h0
    obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice hact _ (eT.symm l).out.2) _ h_card
    have h_pow : B.riemannPhase (Fcm (carayolRescaledBeta B (carayolHalfInt F d))
        ((eT.symm l).out : carayolTangentSpace F)) ((eT.symm j).out : carayolTangentSpace F) ^
        Nat.card (CarayolDualTorsion B) = 1 := by
      simp only [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, ← Complex.exp_natCast_mul]
      rw [show (Nat.card (CarayolDualTorsion B) : ℂ) * (2 * Real.pi * Complex.I *
          B.riemannForm (Fcm (carayolRescaledBeta B (carayolHalfInt F d))
            ((eT.symm l).out : carayolTangentSpace F)) ((eT.symm j).out : carayolTangentSpace F)) =
          2 * Real.pi * Complex.I * B.riemannForm (Fcm (carayolRescaledBeta B (carayolHalfInt F d))
            ((eT.symm l).out : carayolTangentSpace F))
            (Nat.card (CarayolDualTorsion B) • ((eT.symm j).out : carayolTangentSpace F)) by
        simp [← Nat.cast_smul_eq_nsmul ℝ, map_smul]; ring, hm, Complex.exp_eq_one_iff]
      exact ⟨m, by push_cast; ring⟩
    rw [map_mul, map_mul, val_eq_one_of_pow_eq_one hodd.pos.ne' h_pow, mul_one]
    rfl
  have h_le : v (carayolThetaCoord h₁ θ₀ (eT.symm i₀) (pt a)) ≤
      v (carayolThetaCoord h₁ θ₀ (eT.symm k) (pt a)) := by
    rw [h_law i₀, h_law k]
    exact mul_le_mul_of_nonneg_left (ho' (eT.symm l + eT.symm k) hlk' (eT.symm l + eT.symm i₀))
      zero_le
  refine (h_red.landsIn_iff_isUnit k).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [ne_eq, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, hp_eq k, map_div₀,
    not_lt]
  exact one_le_div₀ (v.pos_iff.mpr h_ne) |>.mpr h_le

/-- **Regular bicharacter cocycles near every point of `M`** (Carayol analogue of
`FamilyFromPoints.lean:550-585`): from `CarayolIsNonvanishingIndex`, produces on an open neighborhood
`W` of any `t : Spec B ⟶ M` regular functions `r l m` evaluating at every complex point `η i` in `W`
to the Heisenberg bicharacter `B_i.riemannPhase (F_i β₁ l.out) m.out`. -/
theorem exists_carayol_isRegularOn_bicharacter {J I κ : Type} [AddCommGroup J] [Fintype J]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (incl : J → I) {M : Scheme} {P : I → New.LineBundle M J} (hP : ∀ a, (P a).IsLinearSystem)
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {L : κ → Submodule ℤ (carayolTangentSpace F)} [∀ i, New.IsFullRankLattice (L i)]
    {B : ∀ i, New.ThetaTori.LatticeForm (L i)}
    {Fcm : κ → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ i, New.ThetaTori.IsHermitianAction (L i) (B i) (Fcm i) (carayolHalfInt F d))
    (hodd : ∀ i, Odd (Nat.card (CarayolDualTorsion (B i))))
    (eT : ∀ i, CarayolDualTorsion (B i) ≃+ J)
    {Λ : ∀ i, AddSubgroup (CarayolDualTorsion (B i))}
    (hΛ : ∀ i (x : (B i).dualLattice), QuotientAddGroup.mk x ∈ Λ i ↔
      ∀ y : (B i).dualLattice, QuotientAddGroup.mk y ∈ Λ i → (B i).riemannPhase x y = 1)
    {θ₀ : κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ i, θ₀ i ∈ (B i).thetaSpace (L := lagrangianLattice (B i) (Λ i))
      (carayolRescaledAction (hact i) (hodd i)).multiplier)
    {pt : κ → I → carayolTangentSpace F}
    (hpt_incl : ∀ i (t : J), pt i (incl t) - ((eT i).symm t).out.val ∈ L i)
    (hpt_zero : ∀ i, pt i (incl 0) ∈ L i)
    (hcoords : ∀ i a, (P a).IsHomogeneousCoords (η i) fun t : J ↦
      carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm t) (pt i a))
    (h_index : ∀ (s : M) (a : J), ∃ o : J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {R_loc : CommRingCat} [IsLocalRing R_loc] (t : Spec R_loc ⟶ M) :
    ∃ (W : M.Opens) (r : J → J → New.PointFn M),
      New.LandsIn t W ∧ (∀ l m, (r l m).IsRegularOn W) ∧
      ∀ (i : κ) (l m : J), New.LandsIn (η i) W →
        r l m (CommRingCat.of ℂ) (η i) =
          (B i).riemannPhase (Fcm i (carayolRescaledBeta (B i) (carayolHalfInt F d))
            ((eT i).symm l).out.val) ((eT i).symm m).out.val := by
  let _ := ‹NumberField.IsTotallyReal F›
  choose o _ho ho_neg ho_sub using h_index (t (closedPoint R_loc))
  let W : M.Opens :=
    ⨅ (l : J) (m : J), ((P (incl l)).mul (P (incl 0))).opens (-o m - l, m - o m)
  have hW : New.LandsIn t W := (New.landsIn_iInf _).2 fun l ↦ (New.landsIn_iInf _).2 fun m ↦
    New.landsIn_iff_mem.2 ⟨ho_neg m l _ (by simp), ho_sub m 0 _ (by simp)⟩
  have h_cocycle (l m : J) : ∃ r : New.PointFn M, r.IsRegularOn W ∧ ∀ i : κ,
      New.LandsIn (η i) W →
        r (CommRingCat.of ℂ) (η i) =
          (B i).riemannPhase (Fcm i (carayolRescaledBeta (B i) (carayolHalfInt F d))
            ((eT i).symm l).out.val) ((eT i).symm m).out.val := by
    let Q : New.LineBundle M (J × J) := (P (incl l)).mul (P (incl 0))
    have hW_le : W ≤ Q.opens (-o m - l, m - o m) := (iInf_le _ l).trans (iInf_le _ m)
    refine ⟨Q.transition (-o m - l, m - o m) (m - o m - l, -o m),
      (((hP (incl l)).mul (hP (incl 0))).isRegularOn_transition _ _).mono hW_le, fun i hi ↦ ?_⟩
    let _ : Fintype (CarayolDualTorsion (B i)) := Fintype.ofEquiv J (eT i).symm
    let v_i : J × J → ℂ := fun a ↦
      carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm a.1) (pt i (incl l)) *
      carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm a.2) (pt i (incl 0))
    have hQ_coords : Q.IsHomogeneousCoords (η i) v_i :=
      (hcoords i (incl l)).mul (hcoords i (incl 0))
    have h_unit : IsUnit (v_i (-o m - l, m - o m)) :=
      (hQ_coords.landsIn_iff_isUnit (-o m - l, m - o m)).mp (hi.mono hW_le)
    have h_trans := hQ_coords.transition_eq_mul_inverse (j := (-o m - l, m - o m)) h_unit
      (m - o m - l, -o m)
    rw [Ring.inverse_eq_inv', ← div_eq_mul_inv] at h_trans
    have h0_out : ((0 : CarayolDualTorsion (B i)).out : carayolTangentSpace F) ∈ L i :=
      (QuotientAddGroup.eq_zero_iff _).mp (QuotientAddGroup.out_eq' (0 : CarayolDualTorsion (B i)))
    have h0_mem : pt i (incl 0) - ((0 : CarayolDualTorsion (B i)).out : carayolTangentSpace F) ∈ L i :=
      (L i).sub_mem (hpt_zero i) h0_out
    have h_rp0 (s : CarayolDualTorsion (B i)) :
        (B i).riemannPhase (Fcm i (carayolRescaledBeta (B i) (carayolHalfInt F d))
          ((0 : CarayolDualTorsion (B i)).out : carayolTangentSpace F)) (s.out : carayolTangentSpace F) = 1 := by
      obtain ⟨k, hk⟩ := s.out.2 _ ((hact i).map_mem (carayolRescaledBeta (B i) (carayolHalfInt F d)) _ h0_out)
      have hk' : (B i).riemannForm (Fcm i (carayolRescaledBeta (B i) (carayolHalfInt F d))
          ((0 : CarayolDualTorsion (B i)).out : carayolTangentSpace F)) (s.out : carayolTangentSpace F) =
          (-k : ℤ) := by
        rw [New.riemannForm_swap, hk, Int.cast_neg]
      simp only [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, hk']
      rw [show 2 * Real.pi * Complex.I * (((-k : ℤ) : ℝ) : ℂ) = (-k : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    have h_l_num := carayolThetaCoord_at_dual (hact i) (hodd i) (hΛ i) (hθ₀ i) (hpt_incl i l)
      ((eT i).symm (m - o m - l))
    have h_l_den := carayolThetaCoord_at_dual (hact i) (hodd i) (hΛ i) (hθ₀ i) (hpt_incl i l)
      ((eT i).symm (-o m - l))
    have h_0_num := carayolThetaCoord_at_dual (hact i) (hodd i) (hΛ i) (hθ₀ i) h0_mem
      ((eT i).symm (-o m))
    have h_0_den := carayolThetaCoord_at_dual (hact i) (hodd i) (hΛ i) (hθ₀ i) h0_mem
      ((eT i).symm (m - o m))
    rw [h_rp0] at h_0_num h_0_den
    rw [show (eT i).symm l + (eT i).symm (m - o m - l) = (eT i).symm (m - o m) by
      rw [← map_add]; congr 1; abel] at h_l_num
    rw [show (eT i).symm l + (eT i).symm (-o m - l) = (eT i).symm (-o m) by
      rw [← map_add]; congr 1; abel] at h_l_den
    rw [zero_add] at h_0_num h_0_den
    have h_rp_split := riemannPhase_out_add (carayol_map_mem_dualLattice (hact i)
      (carayolRescaledBeta (B i) (carayolHalfInt F d)) ((eT i).symm l).out.2)
      ((eT i).symm m) ((eT i).symm (-o m - l))
    rw [show (eT i).symm m + (eT i).symm (-o m - l) = (eT i).symm (m - o m - l) by
      rw [← map_add]; congr 1; abel] at h_rp_split
    have h_m (z : carayolTangentSpace F) :
        (carayolRescaledAction (hact i) (hodd i)).multiplier z ≠ 0 := Complex.exp_ne_zero _
    have h_rp_ne : (B i).riemannPhase (Fcm i (carayolRescaledBeta (B i) (carayolHalfInt F d))
        ((eT i).symm l).out.val) ((eT i).symm (-o m - l)).out.val ≠ 0 := by
      simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, Complex.exp_ne_zero]
    have h_den_ne : v_i (-o m - l, m - o m) ≠ 0 := h_unit.ne_zero
    dsimp only [v_i] at h_trans h_den_ne
    rw [h_l_den, h_0_den] at h_den_ne
    have h_th1 : carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i)
        ((eT i).symm (-o m)) 0 ≠ 0 := fun h0 ↦ h_den_ne (by rw [h0]; simp)
    have h_th2 : carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i)
        ((eT i).symm (m - o m)) 0 ≠ 0 := fun h0 ↦ h_den_ne (by rw [h0]; simp)
    rw [h_trans, h_l_num, h_l_den, h_0_num, h_0_den, h_rp_split]
    field_simp [Complex.exp_ne_zero, h_m, h_rp_ne, h_th1, h_th2]
  choose r hr hr_val using h_cocycle
  exact ⟨W, r, hW, hr, fun i l m hi ↦ hr_val l m i hi⟩

end Lib.HilbertGalois.Carayol
