module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.HilbertGalois.Carayol.CarayolThetaClosure
import Lib.HilbertGalois.Carayol.CarayolExpandingNorm
import Lib.HilbertGalois.Carayol.CarayolRiemannRelation
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Mathlib.RingTheory.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Good reduction and `IsCutOutAt` along valuative arcs on `M`

Combines `exists_carayol_good_arc`, `carayolGoodLocRing_properties`,
`carayol_hasGoodReduction_of_isFullRank`, and `carayol_theta_isCutOut_reduction` to prove
`hspec : New.Variety.AllSpecializeTo M.left (fun t ↦ ∃ Z, IsCutOutAt r i_cut σ P t Z)` at every
point of the Carayol base closure `M → Spec R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ArcGoodReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma isCutOut_equiv_reindex' {J₁ J₂ I k : Type} [Field k] {r i : ℕ} {σ : ℕ → ℕ}
    (eT : J₁ ≃ J₂) {Z₁ : Set (J₁ → k)} {p₁ : I → J₁ → k}
    (hcut : ∀ c₁ : J₁, New.Variety.ThetaNull.IsCutOut r i σ c₁ p₁
      (⨅ w ∈ {w ∈ Z₁ | w c₁ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₁))) :
    let Z₂ : Set (J₂ → k) := (fun w j₂ ↦ w (eT.symm j₂)) '' Z₁
    ∀ c₂ : J₂, New.Variety.ThetaNull.IsCutOut r i σ c₂ (fun a j₂ ↦ p₁ a (eT.symm j₂))
      (⨅ w ∈ {w ∈ Z₂ | w c₂ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₂)) := by
  intro Z₂ c₂
  let c₁ := eT.symm c₂
  let I₁ : Ideal (MvPolynomial J₁ k) :=
    ⨅ w ∈ {w ∈ Z₁ | w c₁ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₁)
  let I₂ : Ideal (MvPolynomial J₂ k) :=
    ⨅ w ∈ {w ∈ Z₂ | w c₂ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₂)
  let E := MvPolynomial.renameEquiv k eT
  have h_eval (w : J₁ → k) (f : MvPolynomial J₁ k) :
      MvPolynomial.eval (fun j₂ ↦ w (eT.symm j₂) / w c₁) (E f) =
        MvPolynomial.eval (fun t ↦ w t / w c₁) f := by
    simp [E, MvPolynomial.eval_rename, Function.comp_def]
  have h_mem (f : MvPolynomial J₁ k) : E f ∈ I₂ ↔ f ∈ I₁ := by
    simp only [I₂, I₁, Ideal.mem_iInf, RingHom.mem_ker, Set.mem_ofPred_eq, Z₂, Set.mem_image]
    constructor
    · intro h w ⟨hwZ, hwc⟩
      rw [← h_eval]
      exact h (fun j₂ ↦ w (eT.symm j₂)) ⟨⟨w, hwZ, rfl⟩, hwc⟩
    · rintro h w₂ ⟨⟨w, hwZ, rfl⟩, hwc⟩
      rw [h_eval]
      exact h w ⟨hwZ, hwc⟩
  have h_mem' (g : MvPolynomial J₂ k) : E.symm g ∈ I₁ ↔ g ∈ I₂ := by
    simpa [AlgEquiv.apply_symm_apply] using (h_mem (E.symm g)).symm
  refine ⟨?_, fun j ↦ ?_, fun j hj f hf ↦ ?_⟩
  · have hX : MvPolynomial.X c₂ - (1 : MvPolynomial J₂ k) = E (MvPolynomial.X c₁ - 1) := by
      simp [E, c₁]
    rw [hX, h_mem]
    exact (hcut c₁).X_sub_one_mem
  · let toFunQ : (MvPolynomial J₁ k ⧸ I₁) →ₐ[k] (MvPolynomial J₂ k ⧸ I₂) :=
      Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ k I₂).comp E.toAlgHom) fun f hf ↦ by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (h_mem f).mpr hf
    let invFunQ : (MvPolynomial J₂ k ⧸ I₂) →ₐ[k] (MvPolynomial J₁ k ⧸ I₁) :=
      Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ k I₁).comp E.symm.toAlgHom) fun g hg ↦ by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (h_mem' g).mpr hg
    let eQ : (MvPolynomial J₁ k ⧸ I₁) ≃ₗ[k] (MvPolynomial J₂ k ⧸ I₂) :=
      { toLinearMap := toFunQ.toLinearMap
        invFun := invFunQ.toLinearMap
        left_inv := fun x ↦ by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk I₁ (E.symm (E f)) = Ideal.Quotient.mk I₁ f
          simp
        right_inv := fun y ↦ by
          obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk I₂ (E (E.symm g)) = Ideal.Quotient.mk I₂ g
          simp }
    have h_hom (d : ℕ) (f : MvPolynomial J₁ k) :
        f ∈ MvPolynomial.homogeneousSubmodule J₁ k d ↔ E f ∈ MvPolynomial.homogeneousSubmodule J₂ k d :=
      ⟨fun hf ↦ MvPolynomial.IsHomogeneous.rename_isHomogeneous hf,
       fun hf ↦ by simpa [E] using MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := eT.symm) hf⟩
    have h_hom_map : (MvPolynomial.homogeneousSubmodule J₁ k (r ^ j)).map E.toAlgHom.toLinearMap =
        MvPolynomial.homogeneousSubmodule J₂ k (r ^ j) := by
      ext g
      simp only [Submodule.mem_map, AlgHom.toLinearMap_apply]
      exact ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (h_hom _ f).mp hf,
        fun hg ↦ ⟨E.symm g, (h_hom _ (E.symm g)).mpr (by simpa using hg), by simp⟩⟩
    have h_comp : eQ.toLinearMap.comp (Ideal.Quotient.mkₐ k I₁).toLinearMap =
        (Ideal.Quotient.mkₐ k I₂).toLinearMap.comp E.toAlgHom.toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    have h_map : (New.Variety.ThetaNull.imageMod I₁
        (MvPolynomial.homogeneousSubmodule J₁ k (r ^ j))).map eQ.toLinearMap =
        New.Variety.ThetaNull.imageMod I₂ (MvPolynomial.homogeneousSubmodule J₂ k (r ^ j)) := by
      rw [New.Variety.ThetaNull.imageMod, ← Submodule.map_comp, h_comp, Submodule.map_comp,
        h_hom_map, New.Variety.ThetaNull.imageMod]
    rw [← h_map, (eQ.submoduleMap _).symm.finrank_eq]
    exact (hcut c₁).rank j
  · have hf₁ : E.symm f ∈ MvPolynomial.homogeneousSubmodule J₁ k (r ^ j) :=
      MvPolynomial.IsHomogeneous.rename_isHomogeneous hf
    rw [← h_mem' f, (hcut c₁).mem_iff_vanish j hj (E.symm f) hf₁]
    refine forall_congr' fun a ↦ ?_
    have h_ev : MvPolynomial.eval (p₁ a) (E.symm f) =
        MvPolynomial.eval (fun j₂ ↦ p₁ a (eT.symm j₂)) f := by
      simp [E, MvPolynomial.eval_rename, Function.comp_def]
    rw [h_ev]

private lemma isCutOut_smul {J I k : Type} [Field k] {r i : ℕ} {σ : ℕ → ℕ} {c : J}
    {p : I → J → k} {I₀ : Ideal (MvPolynomial J k)}
    (hcut : New.Variety.ThetaNull.IsCutOut r i σ c p I₀) {u : I → k} (hu : ∀ a, u a ≠ 0) :
    New.Variety.ThetaNull.IsCutOut r i σ c (fun a j ↦ u a * p a j) I₀ where
  X_sub_one_mem := hcut.X_sub_one_mem
  rank := hcut.rank
  mem_iff_vanish j hj f hf := by
    rw [hcut.mem_iff_vanish j hj f hf]
    refine forall_congr' fun a ↦ ?_
    have h_ev : MvPolynomial.eval (fun j ↦ u a * p a j) f =
        u a ^ (r ^ j) * MvPolynomial.eval (p a) f := by
      simpa [MvPolynomial.eval_eq', smul_eq_mul] using
        hf.eval₂_const_mul (RingHom.id k) (p a) (u a)
    rw [h_ev, mul_eq_zero, or_iff_right_of_imp fun h0 ↦ absurd h0 (pow_ne_zero _ (hu a))]

/-- Good reduction at the closed point of a valuative arc `α : Spec V ⟶ M.left` extending `η n`
over a `CarayolGoodPlace`: produces `∃ Z, IsCutOutAt r i_cut σ P (residue ≫ α) Z`. -/
theorem carayol_arc_isCutOutAt {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T i_cut : ℕ} (hr : 1 < r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r N_T hw)}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    {P : C.I → New.LineBundle M.left C.J} (hP : ∀ a : C.I, (P a).IsLinearSystem)
    {σ : ℕ → ℕ} {n : C.κ} {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left}
    (hη_over : ηn ≫ M.hom = Spec.map C.emb)
    (hemb : ∀ c : carayolGoodLocRing D d S_bad r N_T hw,
      C.emb c = cmEmbAt F d τ₀ (c : cmCompositum F d))
    (hcoords : ∀ a : C.I, (P a).IsHomogeneousCoords ηn (C.levelCoords n a))
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    (hα : New.specMap v.valuationSubring.subtype ≫ α = ηn)
    (hmax : (M.hom (α (closedPoint v.valuationSubring))).asIdeal.IsMaximal)
    {z : UpperHalfPlane} {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L}
    {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    (hNT_eq : Nat.card (CarayolDualTorsion B) = N_T)
    (eT : CarayolDualTorsion B ≃ C.J)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    (hL₀ : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {θ₀ : carayolTangentSpace F → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
      (carayolRescaledAction hact hodd).multiplier)
    (hθ₀_ne : θ₀ ≠ 0) {pt : C.I → carayolTangentSpace F}
    (hpt : ∀ j ≤ i_cut, ∀ x : carayolTangentSpace F, r ^ j • x ∈ B.dualLattice →
      ∃ a : C.I, pt a - x ∈ L)
    (hσ : ∀ j : ℕ, Module.finrank ℂ ((r ^ j • B).thetaSpace
        ((carayolRescaledAction hact hodd).multiplier ^ r ^ j)) = σ j)
    (hfib : ∀ (u : carayolTangentSpace F) (t : C.J),
      C.fiberCoords n u t = carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) u)
    (hlev : ∀ (a : C.I) (t : C.J), C.levelCoords n a t = C.fiberCoords n (pt a) t) :
    ∃ Z : Set (C.J → ResidueField v.valuationSubring),
      New.Variety.ThetaNull.IsCutOutAt r i_cut σ P
        (New.specMap (residue v.valuationSubring) ≫ α) Z := by
  let R := carayolGoodLocRing D d S_bad r N_T hw
  let ψ : R →+* v.valuationSubring := (Spec.preimage (α ≫ M.hom)).hom
  have hψ_comp : Spec.preimage (α ≫ M.hom) ≫ CommRingCat.ofHom v.valuationSubring.subtype = C.emb := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    change New.specMap v.valuationSubring.subtype ≫ α ≫ M.hom = Spec.map C.emb
    rw [← Category.assoc, hα, hη_over]
  have hψ_emb (c : R) : (ψ c : ℂ) = cmEmbAt F d τ₀ (c : cmCompositum F d) := by
    have h1 : v.valuationSubring.subtype (ψ c) = C.emb c :=
      congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of ℂ ↦ f c) hψ_comp
    exact h1.trans (hemb c)
  let ρ : 𝓞 (cmCompositum F d) →+* v.valuationSubring :=
    ψ.comp (algebraMap (𝓞 (cmCompositum F d)) R)
  have hρ (c : 𝓞 (cmCompositum F d)) : (ρ c : ℂ) = cmEmbAt F d τ₀ (c : cmCompositum F d) := by
    simpa [ρ] using hψ_emb (algebraMap (𝓞 (cmCompositum F d)) R c)
  have hm_eq : Ideal.comap ψ (maximalIdeal v.valuationSubring) =
      (M.hom (α (closedPoint v.valuationSubring))).asIdeal := by
    have hspec : Spec.map (Spec.preimage (α ≫ M.hom)) (closedPoint v.valuationSubring) =
        M.hom (α (closedPoint v.valuationSubring)) := by
      rw [Spec.map_preimage]; rfl
    rw [← hspec]
    rfl
  have hm_max : (Ideal.comap ψ (maximalIdeal v.valuationSubring)).IsMaximal := hm_eq ▸ hmax
  obtain ⟨w, hw_good, hw_comap⟩ := (carayolGoodLocRing_properties hw).2.2.2.1 _ hm_max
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
      rw [hρ (r : 𝓞 (cmCompositum F d))]
      simp
    rw [← hr_val]
    exact le_antisymm (ρ (r : 𝓞 (cmCompositum F d))).2 (not_lt.mp hr_notMem)
  have hw'_ideal_ne : w'.asIdeal ≠ Ideal.comap ρ (maximalIdeal v.valuationSubring) := by
    rw [hρ_comap]
    intro heq
    exact hw'_ne (w'.ext (by simpa using heq))
  obtain ⟨hG₀, hvT⟩ := carayol_hasGoodReduction_of_isFullRank d z B Fcm hFcm hact hρ hp hr hvr
    (hρ_comap.symm ▸ hp_wE) (hρ_comap.symm ▸ hb_wE) hcop hw'_ideal_ne hp_w' hb_w'
    (hNT_eq.symm ▸ hp_NT)
  have hG : New.ThetaTori.HasGoodReduction B (carayolRescaledAction hact hodd).multiplier v r :=
    { (carayolRescaledAction hact hodd).isAmpleType with
      dual_torsion := hG₀.dual_torsion
      val_eq_one := hG₀.val_eq_one
      one_lt := hG₀.one_lt
      hasMultiplicativeNorm := hG₀.hasMultiplicativeNorm }
  let _ : Fintype (CarayolDualTorsion B) := Fintype.ofEquiv C.J eT.symm
  have h_nonvan : ∀ u : carayolTangentSpace F, ∃ t : CarayolDualTorsion B,
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ t u ≠ 0 := fun u ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (C.fiberCoords_ne n u)
    exact ⟨eT.symm j, by simpa [hfib u j] using hj⟩
  choose l₀ hl₀ using fun a : C.I ↦ (P a).exists_landsIn α
  let p_val : C.I → CarayolDualTorsion B → v.valuationSubring :=
    fun a t ↦ (P a).transition (l₀ a) (eT t) (CommRingCat.of v.valuationSubring) α
  have hp_int (a : C.I) : New.ThetaTori.IsIntegralCoords
      (fun t ↦ carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ t (pt a)) (p_val a) := by
    have hη_in : New.LandsIn ηn ((P a).opens (l₀ a)) := hα ▸ (hl₀ a).comp _
    have hs_unit : IsUnit (C.levelCoords n a (l₀ a)) :=
      ((hcoords a).landsIn_iff_isUnit (l₀ a)).mp hη_in
    refine ⟨C.levelCoords n a (l₀ a), fun t ↦ ?_, eT.symm (l₀ a), ?_⟩
    · have hreg : (P a).transition (l₀ a) (eT t) (CommRingCat.of ℂ) ηn =
          (p_val a t : ℂ) := by
        simpa [p_val, hα] using (hP a).isRegularOn_transition (l₀ a) (eT t)
          (CommRingCat.ofHom v.valuationSubring.subtype) α (hl₀ a)
      rw [← hreg, (hcoords a).transition_eq_mul_inverse hs_unit (eT t), div_eq_mul_inv,
        Ring.inverse_eq_inv', hlev, hfib, eT.symm_apply_apply]
    · have hself : p_val a (eT.symm (l₀ a)) = 1 := by
        simpa [p_val] using (P a).transition_self (l₀ a) _ α (hl₀ a)
      simp [hself]
  obtain ⟨Z₁, hcut₁⟩ := carayol_theta_isCutOut_reduction hact hodd hΛ hG hvT hL₀ hθ₀ hθ₀_ne
    hpt h_nonvan IsLocalRing.residue_surjective hp_int
  have hcut₁' : ∀ c₁ : CarayolDualTorsion B, New.Variety.ThetaNull.IsCutOut r i_cut σ c₁
      (fun a t ↦ residue v.valuationSubring (p_val a t))
      (⨅ w ∈ {w ∈ Z₁ | w c₁ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₁)) := by
    simpa only [funext hσ] using hcut₁
  let Z : Set (C.J → ResidueField v.valuationSubring) := (fun w j ↦ w (eT.symm j)) '' Z₁
  have hcut₂ := isCutOut_equiv_reindex' eT hcut₁'
  refine ⟨Z, fun l hl c ↦ ?_⟩
  let t : Spec (CommRingCat.of (ResidueField v.valuationSubring)) ⟶ M.left :=
    New.specMap (residue v.valuationSubring) ≫ α
  have ht₀ (a : C.I) : New.LandsIn t ((P a).opens (l₀ a)) := (hl₀ a).comp _
  have h_res (a : C.I) (j : C.J) :
      residue v.valuationSubring (p_val a (eT.symm j)) = (P a).transition (l₀ a) j _ t := by
    simpa [p_val, t] using ((hP a).isRegularOn_transition (l₀ a) j
      (CommRingCat.ofHom (residue v.valuationSubring)) α (hl₀ a)).symm
  have h_unit (a : C.I) : (P a).transition (l₀ a) (l a) _ t ≠ 0 :=
    (((hP a).isHomogeneousCoords_transition (ht₀ a)).landsIn_iff_isUnit (l a)).mp (hl a) |>.ne_zero
  have h_scale (a : C.I) (j : C.J) : (P a).transition (l a) j _ t =
      ((P a).transition (l₀ a) (l a) _ t)⁻¹ * residue v.valuationSubring (p_val a (eT.symm j)) := by
    rw [h_res a j]
    have hsec := ((hP a).isSection j).2 (l₀ a) (l a) _ t (ht₀ a) (hl a)
    change (P a).transition (l₀ a) j _ t =
      (P a).transition (l₀ a) (l a) _ t * (P a).transition (l a) j _ t at hsec
    rw [hsec, inv_mul_cancel_left₀ (h_unit a)]
  have h_scale_fn :
      (fun a j ↦ (P a).transition (l a) j _ (New.specMap (residue v.valuationSubring) ≫ α)) =
        fun a j ↦ ((P a).transition (l₀ a) (l a) _ t)⁻¹ *
          residue v.valuationSubring (p_val a (eT.symm j)) :=
    funext fun a ↦ funext fun j ↦ h_scale a j
  rw [h_scale_fn]
  exact isCutOut_smul (hcut₂ c) (fun a ↦ inv_ne_zero (h_unit a))

/-- **Concrete `P3` Producer (`hspec`)**: given a finite dense subfamily `j : ι → C.κ` on a proper
`M → Spec (carayolGoodLocRing ...)` with `P` linear systems having `C.levelCoords` at `η`, proves
`New.Variety.AllSpecializeTo M.left (fun t ↦ ∃ Z, IsCutOutAt r i_cut σ P t Z)`. -/
theorem carayol_allSpecializeTo_isCutOutAt {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T i_cut : ℕ} (hr : 1 < r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r N_T hw)}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))} [IsProper M.hom]
    {ι : Type} [Finite ι] (j : ι → C.κ)
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (h_dense : New.IsDenseFamily fun a : ι ↦ η (j a))
    (hη_over : ∀ n : C.κ, η n ≫ M.hom = Spec.map C.emb)
    (hemb : ∀ c : carayolGoodLocRing D d S_bad r N_T hw,
      C.emb c = cmEmbAt F d τ₀ (c : cmCompositum F d))
    {P : C.I → New.LineBundle M.left C.J} (hP : ∀ a : C.I, (P a).IsLinearSystem)
    (hcoords : ∀ (n : C.κ) (a : C.I), (P a).IsHomogeneousCoords (η n) (C.levelCoords n a))
    {σ : ℕ → ℕ}
    (htheta : ∀ n : C.κ,
      ∃ (z : UpperHalfPlane) (L : Submodule ℤ (carayolTangentSpace F)) (_ : New.IsFullRankLattice L)
        (B : New.ThetaTori.LatticeForm L)
        (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
        (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
        (hodd : Odd (Nat.card (CarayolDualTorsion B)))
        (eT : CarayolDualTorsion B ≃ C.J)
        (Λ : AddSubgroup (CarayolDualTorsion B)) (θ₀ : carayolTangentSpace F → ℂ)
        (pt : C.I → carayolTangentSpace F),
        (∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) ∧
        Nat.card (CarayolDualTorsion B) = N_T ∧
        (∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
          ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1) ∧
        carayolRTorsionLattice L r ≤ lagrangianLattice B Λ ∧
        θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
          (carayolRescaledAction hact hodd).multiplier ∧
        θ₀ ≠ 0 ∧
        (∀ k ≤ i_cut, ∀ x : carayolTangentSpace F, r ^ k • x ∈ B.dualLattice →
          ∃ a : C.I, pt a - x ∈ L) ∧
        (∀ k : ℕ, Module.finrank ℂ ((r ^ k • B).thetaSpace
            ((carayolRescaledAction hact hodd).multiplier ^ r ^ k)) = σ k) ∧
        (∀ (u : carayolTangentSpace F) (t : C.J),
          C.fiberCoords n u t = carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) u) ∧
        (∀ (a : C.I) (t : C.J), C.levelCoords n a t = C.fiberCoords n (pt a) t)) :
    New.Variety.AllSpecializeTo M.left fun {k : Type} [Field k]
      (t : Spec (CommRingCat.of k) ⟶ M.left) ↦
        ∃ Z : Set (C.J → k), New.Variety.ThetaNull.IsCutOutAt r i_cut σ P t Z := by
  have : IsNoetherianRing (carayolGoodLocRing D d S_bad r N_T hw) :=
    (carayolGoodLocRing_properties hw).1
  intro s
  obtain ⟨i, v, α, hα, h_spec, hmax⟩ := exists_carayol_good_arc j h_dense s
  obtain ⟨z, L, hL_full, B, Fcm, hact, hodd, eT, Λ, θ₀, pt,
    hFcm, hNT_eq, hΛ, hL₀, hθ₀, hθ₀_ne, hpt, hσ, hfib, hlev⟩ := htheta (j i)
  let _ := hL_full
  obtain ⟨Z, hZ⟩ := carayol_arc_isCutOutAt hr hP (hη_over (j i)) hemb (hcoords (j i)) hα hmax
    hFcm hact hodd hNT_eq eT hΛ hL₀ hθ₀ hθ₀_ne hpt hσ hfib hlev
  refine ⟨ResidueField v.valuationSubring, inferInstance, inferInstance,
    New.specMap (residue v.valuationSubring) ≫ α, ?_, Z, hZ⟩
  rwa [← comap_closedPoint (residue v.valuationSubring)] at h_spec

end ArcGoodReduction

end Lib.HilbertGalois.Carayol
