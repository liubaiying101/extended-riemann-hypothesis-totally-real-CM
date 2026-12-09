module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.HolomorphicIdentity
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext

/-!
# Holomorphic Pullback Lifts & Closed Equalizers in Separated Schemes (`GlobalEval/ZeroSectionClosed`)

Provides geometric tools for spreading fiber isogenies across a connected ball `B ⊆ ℍ^F`:
1. `holomorphicAt_congr`: local congruence of `New.HolomorphicAt`.
2. `holomorphicAt_pullback_lift`: if `α : P → (Spec ℂ ⟶ X)` and `β : P → (Spec ℂ ⟶ Y)` are
   holomorphic at `z₀` with `α z ≫ f = β z ≫ g`, then `z ↦ pullback.lift (α z) (β z) _` is
   holomorphic at `z₀` into `pullback f g`.
3. `eq_of_mem_range_diagonal`: for a separated morphism `π : A ⟶ S` and `q, r : Spec ℂ ⟶ A`
   over the same point of `S`, `q = r ↔ pullback.lift q r _ specCPt ∈ Set.range (pullback.diagonal π)`.
4. `isClosed_eq_of_holomorphicAt_separated`: for two holomorphic families `q, r` into a separated
   `S`-scheme `A ⟶ S` over the same base family, `{z : B | q z.1 = r z.1}` is closed in `B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits Opposite TopologicalSpace Topology
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover New New.PointFn
open scoped Classical TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section PullbackHolomorphic

variable {P : Type} [New.FinComplexSpace P]

/-- `New.HolomorphicAt` is preserved by eventual equality in `𝓝 z₀`. -/
theorem holomorphicAt_congr {X : Scheme.{0}} {φ ψ : P → (Spec (.of ℂ) ⟶ X)} {z₀ : P}
    (hφ : New.HolomorphicAt φ z₀) (hev : φ =ᶠ[𝓝 z₀] ψ) :
    New.HolomorphicAt ψ z₀ := by
  intro U f hf hL
  have hL' : New.LandsIn (φ z₀) U := by rwa [hev.self_of_nhds]
  obtain ⟨hland, han⟩ := hφ hf hL'
  refine ⟨?_, ?_⟩
  · filter_upwards [hland, hev] with z hz hzeq
    rwa [← hzeq]
  · refine han.congr ?_
    filter_upwards [hev] with z hzeq
    rw [hzeq]

/-- For `f : X ⟶ S` and `g : Y ⟶ S`, if `α : P → (Spec ℂ ⟶ X)` and `β : P → (Spec ℂ ⟶ Y)` are
holomorphic at `z₀` and satisfy `α z ≫ f = β z ≫ g`, then `z ↦ pullback.lift (α z) (β z) _` is
holomorphic at `z₀`. -/
theorem holomorphicAt_pullback_lift {X Y S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S}
    {α : P → (Spec (.of ℂ) ⟶ X)} {β : P → (Spec (.of ℂ) ⟶ Y)}
    (hcomm : ∀ z, α z ≫ f = β z ≫ g) {z₀ : P}
    (hα : New.HolomorphicAt α z₀) (hβ : New.HolomorphicAt β z₀) :
    New.HolomorphicAt (fun z ↦ pullback.lift (α z) (β z) (hcomm z)) z₀ := by
  let ptS : S := (α z₀ ≫ f) specCPt
  obtain ⟨_, ⟨W, hW_aff, rfl⟩, hptW, _⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ptS) isOpen_univ
  have hα_fW : α z₀ specCPt ∈ f ⁻¹ᵁ W := hptW
  have hβ_gW : β z₀ specCPt ∈ g ⁻¹ᵁ W := by
    change g (β z₀ specCPt) ∈ W
    rw [← Scheme.Hom.comp_apply, ← hcomm z₀]; exact hptW
  obtain ⟨_, ⟨U, hU_aff, rfl⟩, hαU, hUW_s⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hα_fW (f ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨V, hV_aff, rfl⟩, hβV, hVW_s⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hβ_gW (g ⁻¹ᵁ W).isOpen
  have hUW : U ≤ f ⁻¹ᵁ W := hUW_s
  have hVW : V ≤ g ⁻¹ᵁ W := hVW_s
  let fR : CommRingCat.of Γ(S, W) ⟶ CommRingCat.of Γ(X, U) := f.appLE W U hUW
  let gR : CommRingCat.of Γ(S, W) ⟶ CommRingCat.of Γ(Y, V) := g.appLE W V hVW
  let _ : Algebra Γ(S, W) Γ(X, U) := fR.hom.toAlgebra
  let _ : Algebra Γ(S, W) Γ(Y, V) := gR.hom.toAlgebra
  have hf_spec : hU_aff.fromSpec ≫ f = Spec.map fR ≫ hW_aff.fromSpec :=
    (hW_aff.SpecMap_appLE_fromSpec f hU_aff hUW).symm
  have hg_spec : hV_aff.fromSpec ≫ g = Spec.map gR ≫ hW_aff.fromSpec :=
    (hW_aff.SpecMap_appLE_fromSpec g hV_aff hVW).symm
  let T : Scheme.{0} := Spec (.of (Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V)))
  let incL : CommRingCat.of Γ(X, U) ⟶ CommRingCat.of (Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V)) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := Γ(S, W)) (S := Γ(S, W))
      (A := Γ(X, U)) (B := Γ(Y, V))).toRingHom
  let incR : CommRingCat.of Γ(Y, V) ⟶ CommRingCat.of (Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V)) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := Γ(S, W)) (A := Γ(X, U))
      (B := Γ(Y, V))).toRingHom
  have hsq_R : fR ≫ incL = gR ≫ incR := by
    ext r
    have hf1 : fR.hom r = r • (1 : Γ(X, U)) := by rw [Algebra.smul_def, mul_one]; rfl
    have hg1 : gR.hom r = r • (1 : Γ(Y, V)) := by rw [Algebra.smul_def, mul_one]; rfl
    change (fR.hom r) ⊗ₜ[Γ(S, W)] (1 : Γ(Y, V)) = (1 : Γ(X, U)) ⊗ₜ[Γ(S, W)] (gR.hom r)
    rw [hf1, hg1, TensorProduct.smul_tmul]
  have hT_comm : (Spec.map incL ≫ hU_aff.fromSpec) ≫ f = (Spec.map incR ≫ hV_aff.fromSpec) ≫ g := by
    rw [Category.assoc, hf_spec, Category.assoc, hg_spec, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, hsq_R]
  let ιT : T ⟶ pullback f g :=
    pullback.lift (Spec.map incL ≫ hU_aff.fromSpec) (Spec.map incR ≫ hV_aff.fromSpec) hT_comm
  have hα_near : ∀ᶠ z in 𝓝 z₀, New.LandsIn (α z) U :=
    (hα (PointFn.isRegularOn_ofSection (1 : Γ(X, U))) (landsIn_iff_mem.mpr hαU)).1
  have hβ_near : ∀ᶠ z in 𝓝 z₀, New.LandsIn (β z) V :=
    (hβ (PointFn.isRegularOn_ofSection (1 : Γ(Y, V))) (landsIn_iff_mem.mpr hβV)).1
  have hW_of_U : ∀ z, New.LandsIn (α z) U → New.LandsIn (α z ≫ f) W := fun z hz ↦
    landsIn_iff_mem.mpr (hUW (landsIn_iff_mem.mp hz))
  have hcomp_eval : ∀ z (hUz : New.LandsIn (α z) U) (hVz : New.LandsIn (β z) V),
      fR ≫ PointFn.evalSection (α z) hUz = gR ≫ PointFn.evalSection (β z) hVz := by
    intro z hUz hVz
    have hleU : ⊤ ≤ (α z) ⁻¹ᵁ U := fun x _ ↦ hUz trivial
    have hleV : ⊤ ≤ (β z) ⁻¹ᵁ V := fun x _ ↦ hVz trivial
    have h1 : fR ≫ PointFn.evalSection (α z) hUz =
        PointFn.evalSection (α z ≫ f) (hW_of_U z hUz) := by
      dsimp only [fR, PointFn.evalSection]
      rw [← Category.assoc]
      exact congrArg (· ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
        (Scheme.Hom.appLE_comp_appLE (α z) f W U ⊤ hUW hleU)
    have h2 : gR ≫ PointFn.evalSection (β z) hVz =
        PointFn.evalSection (β z ≫ g) (hcomm z ▸ hW_of_U z hUz) := by
      dsimp only [gR, PointFn.evalSection]
      rw [← Category.assoc]
      exact congrArg (· ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
        (Scheme.Hom.appLE_comp_appLE (β z) g W V ⊤ hVW hleV)
    rw [h1, h2]
    have htr : ∀ {h₁ h₂ : Spec (.of ℂ) ⟶ S} (heq : h₁ = h₂)
        (hl₁ : New.LandsIn h₁ W) (hl₂ : New.LandsIn h₂ W),
        PointFn.evalSection h₁ hl₁ = PointFn.evalSection h₂ hl₂ := by
      rintro _ _ rfl _ _; rfl
    exact htr (hcomm z) _ _
  let liftRing (z : P) (hUz : New.LandsIn (α z) U) (hVz : New.LandsIn (β z) V) :
      Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V) →+* ℂ :=
    let _ : Algebra Γ(S, W) ℂ := (fR ≫ PointFn.evalSection (α z) hUz).hom.toAlgebra
    let φL : Γ(X, U) →ₐ[Γ(S, W)] ℂ :=
      { toRingHom := (PointFn.evalSection (α z) hUz).hom
        commutes' := fun _ ↦ rfl }
    let φR : Γ(Y, V) →ₐ[Γ(S, W)] ℂ :=
      { toRingHom := (PointFn.evalSection (β z) hVz).hom
        commutes' := fun r ↦ by
          change (gR ≫ PointFn.evalSection (β z) hVz).hom r =
            (fR ≫ PointFn.evalSection (α z) hUz).hom r
          rw [hcomp_eval z hUz hVz] }
    (Algebra.TensorProduct.lift φL φR (fun _ _ ↦ mul_comm _ _)).toRingHom
  let φ : P → (Spec (.of ℂ) ⟶ T) := fun z ↦
    if h : New.LandsIn (α z) U ∧ New.LandsIn (β z) V then
      Spec.map (CommRingCat.ofHom (liftRing z h.1 h.2))
    else
      Spec.map (CommRingCat.ofHom (liftRing z₀ (landsIn_iff_mem.mpr hαU) (landsIn_iff_mem.mpr hβV)))
  have hφ_hol : New.HolomorphicAt φ z₀ := by
    refine HasGermAt.of_affine (isAffineOpen_top T) (Filter.Eventually.of_forall fun _ ↦ landsIn_top)
      fun s ↦ ?_
    let t : Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V) :=
      (Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V)))).hom.hom s
    have h_ev : (fun z ↦ PointFn.ofSection s (.of ℂ) (φ z)) =ᶠ[𝓝 z₀]
        fun z ↦ if h : New.LandsIn (α z) U ∧ New.LandsIn (β z) V then
          liftRing z h.1 h.2 t else 0 := by
      filter_upwards [hα_near, hβ_near] with z hUz hVz
      simp only [φ, hUz, hVz, and_self, ↓reduceDIte]
      rw [PointFn.ofSection_eq landsIn_top]
      have hspec : (Spec.map (CommRingCat.ofHom (liftRing z hUz hVz))).appLE ⊤ ⊤ (by simp) s =
          (Scheme.ΓSpecIso (.of ℂ)).inv.hom (liftRing z hUz hVz t) := by
        have hnat := ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (liftRing z hUz hVz))) t
        have hst : (Scheme.ΓSpecIso _).inv.hom t = s :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id s
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hst] at hnat
        change ((Spec (.of ℂ)).presheaf.map (homOfLE _).op).hom
            ((Spec.map (CommRingCat.ofHom (liftRing z hUz hVz))).appTop.hom s) = _
        rw [Subsingleton.elim (homOfLE _) (𝟙 (⊤ : (Spec (.of ℂ)).Opens)), op_id,
          (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
        exact hnat.symm
      change (Scheme.ΓSpecIso (.of ℂ)).hom.hom
          ((Spec.map (CommRingCat.ofHom (liftRing z hUz hVz))).appLE ⊤ ⊤ _ s) = _
      rw [hspec]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id _
    have hlift_tmul : ∀ z (hUz : New.LandsIn (α z) U) (hVz : New.LandsIn (β z) V)
        (a : Γ(X, U)) (b : Γ(Y, V)),
        liftRing z hUz hVz (a ⊗ₜ[Γ(S, W)] b) =
          (PointFn.evalSection (α z) hUz).hom a * (PointFn.evalSection (β z) hVz).hom b := by
      intro z hUz hVz a b
      dsimp only [liftRing]
      let _ : Algebra Γ(S, W) ℂ := (fR ≫ PointFn.evalSection (α z) hUz).hom.toAlgebra
      exact Algebra.TensorProduct.lift_tmul _ _ _ a b
    refine (AnalyticAt.congr ?_ h_ev.symm)
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have ha : AnalyticAt ℂ (fun z ↦ PointFn.ofSection a (.of ℂ) (α z)) z₀ :=
        (hα (PointFn.isRegularOn_ofSection a) (landsIn_iff_mem.mpr hαU)).2
      have hb : AnalyticAt ℂ (fun z ↦ PointFn.ofSection b (.of ℂ) (β z)) z₀ :=
        (hβ (PointFn.isRegularOn_ofSection b) (landsIn_iff_mem.mpr hβV)).2
      refine (ha.mul hb).congr ?_
      filter_upwards [hα_near, hβ_near] with z hUz hVz
      simp only [hUz, hVz, and_self, ↓reduceDIte, Pi.mul_apply, hlift_tmul]
      rw [PointFn.ofSection_eq hUz, PointFn.ofSection_eq hVz]
    | add t₁ t₂ h₁ h₂ =>
      refine (h₁.add h₂).congr ?_
      filter_upwards [hα_near, hβ_near] with z hUz hVz
      simp [hUz, hVz, map_add]
  have hlift_tmul : ∀ z (hUz : New.LandsIn (α z) U) (hVz : New.LandsIn (β z) V)
      (a : Γ(X, U)) (b : Γ(Y, V)),
      liftRing z hUz hVz (a ⊗ₜ[Γ(S, W)] b) =
        (PointFn.evalSection (α z) hUz).hom a * (PointFn.evalSection (β z) hVz).hom b := by
    intro z hUz hVz a b
    dsimp only [liftRing]
    let _ : Algebra Γ(S, W) ℂ := (fR ≫ PointFn.evalSection (α z) hUz).hom.toAlgebra
    exact Algebra.TensorProduct.lift_tmul _ _ _ a b
  have hev_fac : (fun z ↦ φ z ≫ ιT) =ᶠ[𝓝 z₀] fun z ↦ pullback.lift (α z) (β z) (hcomm z) := by
    filter_upwards [hα_near, hβ_near] with z hUz hVz
    simp only [φ, hUz, hVz, and_self, ↓reduceDIte]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp]
      have hL : incL ≫ CommRingCat.ofHom (liftRing z hUz hVz) = PointFn.evalSection (α z) hUz := by
        ext a; change liftRing z hUz hVz (a ⊗ₜ[Γ(S, W)] 1) = _
        rw [hlift_tmul, map_one, mul_one]
      rw [hL]
      exact PointFn.map_evalSection_fromSpec hU_aff hUz
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ← Spec.map_comp]
      have hR : incR ≫ CommRingCat.ofHom (liftRing z hUz hVz) = PointFn.evalSection (β z) hVz := by
        ext b; change liftRing z hUz hVz (1 ⊗ₜ[Γ(S, W)] b) = _
        rw [hlift_tmul, map_one, one_mul]
      rw [hR]
      exact PointFn.map_evalSection_fromSpec hV_aff hVz
  exact holomorphicAt_congr (hφ_hol.comp_hom ιT) hev_fac

end PullbackHolomorphic

section SeparatedDiagonal

/-- For a separated morphism `π : A ⟶ S` and two `ℂ`-points `q, r : Spec (.of ℂ) ⟶ A` over the
same point of `S`, `q = r` iff `pullback.lift q r hqr specCPt` lies in the range of the diagonal. -/
theorem eq_of_mem_range_diagonal {A S : Scheme.{0}} (π : A ⟶ S) [IsSeparated π]
    {q r : Spec (.of ℂ) ⟶ A} (hqr : q ≫ π = r ≫ π)
    (hmem : pullback.lift q r hqr specCPt ∈ Set.range (pullback.diagonal π)) :
    q = r := by
  let δ := pullback.diagonal π
  let d := pullback.lift q r hqr
  obtain ⟨a₀, ha₀⟩ := hmem
  have hker : δ.ker ≤ d.ker := by
    intro U b hb
    have hb0 : δ.app U.1 b = 0 := δ.ideal_ker_le U hb
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    by_cases hdU : d specCPt ∈ U.1
    · have haU : δ a₀ ∈ U.1 := by rwa [ha₀]
      have hst_δ : (δ.stalkMap a₀).hom ((pullback π π).presheaf.germ U.1 (δ a₀) haU b) = 0 := by
        have hg := ConcreteCategory.congr_hom (δ.germ_stalkMap U.1 a₀ haU) b
        simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hb0,
          map_zero] using hg
      have hnonunit : ¬ IsUnit ((pullback π π).presheaf.germ U.1 (d specCPt) hdU b) := by
        have hnu : ¬ IsUnit ((pullback π π).presheaf.germ U.1 (δ a₀) haU b) := fun hu ↦ by
          have h1 := hu.map (δ.stalkMap a₀).hom
          rw [hst_δ] at h1
          exact not_isUnit_zero h1
        have htr : ∀ {x₁ x₂ : (pullback π π : Scheme.{0})} (hx : x₁ = x₂)
            (h₁ : x₁ ∈ U.1) (h₂ : x₂ ∈ U.1),
            ¬ IsUnit ((pullback π π).presheaf.germ U.1 x₁ h₁ b) →
            ¬ IsUnit ((pullback π π).presheaf.germ U.1 x₂ h₂ b) := by
          rintro _ _ rfl _ _ h; exact h
        exact htr ha₀ haU hdU hnu
      have htop : d ⁻¹ᵁ U.1 = ⊤ := TopologicalSpace.Opens.ext
        (Set.eq_univ_iff_forall.mpr fun x ↦ by rw [Subsingleton.elim x specCPt]; exact hdU)
      let eTop : Γ(Spec (.of ℂ), d ⁻¹ᵁ U.1) ≃+* ℂ :=
        ((Spec (.of ℂ)).presheaf.mapIso (eqToIso htop.symm).op ≪≫
          Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
      by_contra h0
      have hu : IsUnit (d.app U.1 b) := by
        have hc : eTop (d.app U.1 b) ≠ 0 := fun hz ↦ h0 (eTop.map_eq_zero_iff.mp hz)
        simpa using (Ne.isUnit hc).map eTop.symm.toRingHom
      have hgu : IsUnit ((d.stalkMap specCPt).hom
          ((pullback π π).presheaf.germ U.1 (d specCPt) hdU b)) := by
        have hg := ConcreteCategory.congr_hom (d.germ_stalkMap U.1 specCPt hdU) b
        simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using
          hg.symm ▸ hu.map ((Spec (.of ℂ)).presheaf.germ (d ⁻¹ᵁ U.1) specCPt hdU).hom
      exact hnonunit (isUnit_of_map_unit (d.stalkMap specCPt).hom _ hgu)
    · have hbot : d ⁻¹ᵁ U.1 = ⊥ := TopologicalSpace.Opens.ext
        (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hdU (Subsingleton.elim x specCPt ▸ hx))
      have hsub : Subsingleton Γ(Spec (.of ℂ), d ⁻¹ᵁ U.1) := by
        rw [hbot]
        let e : Γ(Spec (.of ℂ), ⊥) ≅ CommRingCat.of PUnit :=
          ((Spec (.of ℂ)).sheaf.isTerminalOfEmpty).uniqueUpToIso CommRingCat.punitIsTerminal
        exact e.commRingCatIsoToRingEquiv.symm.surjective.subsingleton
      exact hsub.elim _ _
  let t : Spec (.of ℂ) ⟶ A := IsClosedImmersion.lift δ d hker
  have ht : t ≫ δ = d := IsClosedImmersion.lift_fac δ d hker
  have hq : t = q := by
    calc t = t ≫ (δ ≫ pullback.fst π π) := by simp [δ]
      _ = (t ≫ δ) ≫ pullback.fst π π := (Category.assoc _ _ _).symm
      _ = d ≫ pullback.fst π π := congrArg (· ≫ _) ht
      _ = q := pullback.lift_fst q r hqr
  have hr : t = r := by
    calc t = t ≫ (δ ≫ pullback.snd π π) := by simp [δ]
      _ = (t ≫ δ) ≫ pullback.snd π π := (Category.assoc _ _ _).symm
      _ = d ≫ pullback.snd π π := congrArg (· ≫ _) ht
      _ = r := pullback.lift_snd q r hqr
  exact hq.symm.trans hr

/-- In a separated `S`-scheme `A ⟶ S`, the equality locus of two holomorphic families of `ℂ`-points
over the same base family on an open set `B` is closed in `B`. -/
theorem isClosed_eq_of_holomorphicAt_separated
    {P : Type} [New.FinComplexSpace P]
    {A S : Scheme.{0}} (π : A ⟶ S) [IsSeparated π] {B : Set P}
    {q r : P → (Spec (.of ℂ) ⟶ A)} (hqr : ∀ z, q z ≫ π = r z ≫ π)
    (hq : ∀ z ∈ B, New.HolomorphicAt q z) (hr : ∀ z ∈ B, New.HolomorphicAt r z) :
    IsClosed {z : B | q z.1 = r z.1} := by
  have hd_hol : ∀ z ∈ B, New.HolomorphicAt (fun w ↦ pullback.lift (q w) (r w) (hqr w)) z :=
    fun z hz ↦ holomorphicAt_pullback_lift hqr (hq z hz) (hr z hz)
  have hcont : Continuous (fun z : B ↦ pullback.lift (q z.1) (r z.1) (hqr z.1) specCPt) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_holomorphicAt_pt hd_hol)
  have hcl : IsClosed (Set.range (pullback.diagonal π)) :=
    (inferInstance : IsClosedImmersion (pullback.diagonal π)).isClosedEmbedding.isClosed_range
  have heq : {z : B | q z.1 = r z.1} =
      (fun z : B ↦ pullback.lift (q z.1) (r z.1) (hqr z.1) specCPt) ⁻¹'
        Set.range (pullback.diagonal π) := by
    ext z; constructor
    · intro h
      have h' : q z.1 = r z.1 := h
      refine ⟨q z.1 specCPt, ?_⟩
      have hfac : q z.1 ≫ pullback.diagonal π = pullback.lift (q z.1) (r z.1) (hqr z.1) := by
        apply pullback.hom_ext <;> simp [h']
      exact congrArg (fun f : Spec (.of ℂ) ⟶ pullback π π ↦ f specCPt) hfac
    · exact fun h ↦ eq_of_mem_range_diagonal π (hqr z.1) h
  rw [heq]
  exact hcl.preimage hcont

end SeparatedDiagonal

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
