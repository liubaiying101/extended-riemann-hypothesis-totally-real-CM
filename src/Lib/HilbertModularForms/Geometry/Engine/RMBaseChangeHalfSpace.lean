module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NCover
import Mathlib.Tactic.Lemma

/-!
# Complex Base Change of `X.U_ab` and Holomorphic Half-Space Evaluation

Constructs the canonical `ℂ`-base change `rmBaseChangeOpen X := X.U_ab ×_{Spec O} Spec ℂ`
with canonical half-space points `rmBaseChangeEta X : ℍ^F → rmBaseChangeOpen X(ℂ)`, and
proves `holomorphicAt_rmBaseChangeEta`: every regular function on any open of
`rmBaseChangeOpen X` evaluates holomorphically along `rmBaseChangeEta X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Over TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
  TauCeti TauCeti.AlgebraicGeometry
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section BaseChangeHalfSpace

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Complex base change `X.U_ab ×_{Spec O} Spec ℂ` of the open abelian locus `X.U_ab`. -/
def rmBaseChangeOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C) : Scheme.{0} :=
  Limits.pullback (X.U_ab.ι ≫ C.scheme.hom) (Spec.map (CommRingCat.ofHom ιO))

/-- Canonical structure morphism `rmBaseChangeOpen X ⟶ Spec (.of ℂ)`. -/
def rmBaseChangeOpenOver (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    rmBaseChangeOpen X ⟶ Spec (.of ℂ) :=
  Limits.pullback.snd (X.U_ab.ι ≫ C.scheme.hom) (Spec.map (CommRingCat.ofHom ιO))

/-- Canonical projection `rmBaseChangeOpen X ⟶ X.U_ab.toScheme`. -/
def rmBaseChangeOpenProj (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    rmBaseChangeOpen X ⟶ X.U_ab.toScheme :=
  Limits.pullback.fst (X.U_ab.ι ≫ C.scheme.hom) (Spec.map (CommRingCat.ofHom ιO))

/-- Canonical `Spec ℂ`-points of `rmBaseChangeOpen X` lifting `X.ηU τ`. -/
def rmBaseChangeEta (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ rmBaseChangeOpen X :=
  Limits.pullback.lift (X.ηU τ) (𝟙 (Spec (.of ℂ))) (by
    rw [Category.id_comp, ← Category.assoc, X.ηU_eq]
    exact (C.point τ).w)

@[simp]
theorem rmBaseChangeEta_proj (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) :
    rmBaseChangeEta X τ ≫ rmBaseChangeOpenProj X = X.ηU τ :=
  Limits.pullback.lift_fst _ _ _

@[simp]
theorem rmBaseChangeEta_over (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) :
    rmBaseChangeEta X τ ≫ rmBaseChangeOpenOver X = 𝟙 (Spec (.of ℂ)) :=
  Limits.pullback.lift_snd _ _ _

private lemma complex_analyticAt_of_ofSection_base {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {W₀ : X.U_ab.toScheme.Opens} (b : Γ(X.U_ab.toScheme, W₀)) {τ₀ : HilbertHalfSpace F}
    (hW₀ : LandsIn (X.ηU τ₀) W₀) :
    (∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
        LandsIn (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₀) ∧
      AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
        ofSection b (.of ℂ) (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))))
        (fun w ↦ (τ₀ w : ℂ)) := by
  have heq : (fun w ↦ UpperHalfPlane.ofComplex ((τ₀ w : ℂ))) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  exact (rmHalfSpace_holomorphicAt P he hn hr hr1 i ιO X τ₀)
    (isRegularOn_ofSection b) (by simpa [heq] using hW₀)

/-- Every regular section on any open `W ⊆ rmBaseChangeOpen X` evaluates holomorphically along
`τ ↦ rmBaseChangeEta X τ`. -/
theorem holomorphicAt_rmBaseChangeEta (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (W : (rmBaseChangeOpen X).Opens) (r : Γ(rmBaseChangeOpen X, W))
    (τ₀ : HilbertHalfSpace F) (hW : LandsIn (rmBaseChangeEta X τ₀) W) :
    (∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
        LandsIn (rmBaseChangeEta X (fun w ↦ UpperHalfPlane.ofComplex (z w))) W) ∧
      AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
        ofSection r (.of ℂ) (rmBaseChangeEta X (fun w ↦ UpperHalfPlane.ofComplex (z w))))
        (fun w ↦ (τ₀ w : ℂ)) := by
  let Uℂ := rmBaseChangeOpen X
  let p₁ := rmBaseChangeOpenProj X
  let p₂ := rmBaseChangeOpenOver X
  let ηℂ := rmBaseChangeEta X
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  obtain ⟨W₀, hW₀_aff, hηW₀⟩ := exists_isAffineOpen_landsIn (X.ηU τ₀)
  let W₁ : Uℂ.Opens := p₁ ⁻¹ᵁ W₀
  let s₀ : X.U_ab.toScheme ⟶ Spec (.of O) := X.U_ab.ι ≫ C.scheme.hom
  let gO : Spec (.of ℂ) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom ιO)
  let B := Γ(X.U_ab.toScheme, W₀)
  let ρ : CommRingCat.of O ⟶ B := Spec.preimage (hW₀_aff.fromSpec ≫ s₀)
  have hρ : Spec.map ρ = hW₀_aff.fromSpec ≫ s₀ := Spec.map_preimage _
  let _ : Algebra O B := ρ.hom.toAlgebra
  let _ : Algebra O ℂ := ιO.toAlgebra
  let Paff := Limits.pullback (Spec.map ρ) gO
  have hPaff_range : Set.range (Limits.pullback.fst (Spec.map ρ) gO ≫ hW₀_aff.fromSpec) ⊆
      Set.range W₀.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.range_ι]
    exact hW₀_aff.opensRange_fromSpec.le ⟨_, rfl⟩
  let fst_W : Paff ⟶ W₀.toScheme := IsOpenImmersion.lift W₀.ι
    (Limits.pullback.fst (Spec.map ρ) gO ≫ hW₀_aff.fromSpec) hPaff_range
  have hfst_W : fst_W ≫ W₀.ι = Limits.pullback.fst (Spec.map ρ) gO ≫ hW₀_aff.fromSpec :=
    IsOpenImmersion.lift_fac _ _ _
  let toU : Paff ⟶ Uℂ :=
    Limits.pullback.lift (fst_W ≫ W₀.ι) (Limits.pullback.snd (Spec.map ρ) gO) (by
      change (fst_W ≫ W₀.ι) ≫ s₀ = Limits.pullback.snd (Spec.map ρ) gO ≫ gO
      rw [hfst_W, Category.assoc, ← hρ, Limits.pullback.condition])
  have htoU_range : Set.range toU ⊆ Set.range W₁.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (toU ≫ Limits.pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom ιO))) x ∈ W₀
    erw [Limits.pullback.lift_fst]
    exact (fst_W x).2
  let e_to : Paff ⟶ W₁.toScheme := IsOpenImmersion.lift W₁.ι toU htoU_range
  have he_to : e_to ≫ W₁.ι = toU := IsOpenImmersion.lift_fac _ _ _
  have hfs : hW₀_aff.isoSpec.hom ≫ hW₀_aff.fromSpec = W₀.ι := by
    rw [IsAffineOpen.fromSpec, ← Category.assoc, hW₀_aff.isoSpec.hom_inv_id, Category.id_comp]
  let pW : W₁.toScheme ⟶ W₀.toScheme := p₁.resLE W₀ W₁ le_rfl
  let e_inv : W₁.toScheme ⟶ Paff :=
    Limits.pullback.lift (pW ≫ hW₀_aff.isoSpec.hom) (W₁.ι ≫ p₂) (by
      have h1 : (pW ≫ hW₀_aff.isoSpec.hom) ≫ Spec.map ρ = W₁.ι ≫ p₁ ≫ s₀ := by
        rw [hρ, Category.assoc pW, ← Category.assoc hW₀_aff.isoSpec.hom, hfs, ← Category.assoc pW,
          Scheme.Hom.resLE_comp_ι, Category.assoc]
      rw [h1, show W₁.ι ≫ p₁ ≫ s₀ = W₁.ι ≫ p₂ ≫ gO from
        congrArg (W₁.ι ≫ ·) Limits.pullback.condition, ← Category.assoc])
  have he_lr : e_to ≫ e_inv = 𝟙 Paff := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp,
        ← cancel_mono hW₀_aff.fromSpec, Category.assoc, Category.assoc, hfs,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, he_to]
      change (toU ≫ Limits.pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
        (Spec.map (CommRingCat.ofHom ιO))) = _
      erw [Limits.pullback.lift_fst]
      exact hfst_W
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, ← Category.assoc, he_to]
      change (toU ≫ Limits.pullback.snd (X.U_ab.ι ≫ C.scheme.hom)
        (Spec.map (CommRingCat.ofHom ιO))) = _
      erw [Limits.pullback.lift_snd]
  have he_rl : e_inv ≫ e_to = 𝟙 W₁.toScheme := by
    rw [← cancel_mono W₁.ι, Category.assoc, he_to, Category.id_comp]
    apply Limits.pullback.hom_ext
    · change e_inv ≫ (toU ≫ Limits.pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
        (Spec.map (CommRingCat.ofHom ιO))) = W₁.ι ≫ p₁
      erw [Limits.pullback.lift_fst]
      rw [hfst_W, Limits.pullback.lift_fst_assoc, Category.assoc, hfs, Scheme.Hom.resLE_comp_ι]
    · change e_inv ≫ (toU ≫ Limits.pullback.snd (X.U_ab.ι ≫ C.scheme.hom)
        (Spec.map (CommRingCat.ofHom ιO))) = W₁.ι ≫ p₂
      erw [Limits.pullback.lift_snd]
      rw [Limits.pullback.lift_snd]
  let e_P : Paff ≅ W₁.toScheme := ⟨e_to, e_inv, he_lr, he_rl⟩
  let e_sch : Spec (.of (B ⊗[O] ℂ)) ≅ W₁.toScheme := (pullbackSpecIso O B ℂ).symm ≪≫ e_P
  have hW₁_aff : IsAffineOpen W₁ := IsAffine.of_isIso e_sch.inv
  have hηW₁ : LandsIn (ηℂ τ₀) W₁ := landsIn_iff_mem.mpr <| by
    have hcomp := congrArg (fun m : Spec (.of ℂ) ⟶ X.U_ab.toScheme ↦
        m (IsLocalRing.closedPoint (CommRingCat.of ℂ))) (rmBaseChangeEta_proj X τ₀)
    change p₁ (ηℂ τ₀ (IsLocalRing.closedPoint (CommRingCat.of ℂ))) =
      X.ηU τ₀ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) at hcomp
    change p₁ (ηℂ τ₀ (IsLocalRing.closedPoint (CommRingCat.of ℂ))) ∈ W₀
    rw [hcomp]
    exact landsIn_iff_mem.mp hηW₀
  have hη_inter : LandsIn (ηℂ τ₀) (W ⊓ W₁) :=
    landsIn_iff_mem.mpr ⟨landsIn_iff_mem.mp hW, landsIn_iff_mem.mp hηW₁⟩
  obtain ⟨f, hV_le, hηV⟩ := hW₁_aff.exists_basicOpen_le (V := W ⊓ W₁)
    ⟨ηℂ τ₀ (IsLocalRing.closedPoint (CommRingCat.of ℂ)), landsIn_iff_mem.mp hη_inter⟩
    (landsIn_iff_mem.mp hηW₁)
  let Df : Uℂ.Opens := Uℂ.basicOpen f
  have hDf_le_W : Df ≤ W := hV_le.trans inf_le_left
  have hDf_le_W₁ : Df ≤ W₁ := Uℂ.basicOpen_le f
  have hηDf : LandsIn (ηℂ τ₀) Df := landsIn_iff_mem.mpr hηV
  have he_sch_fst : e_sch.hom ≫ W₁.ι ≫ p₁ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := B) (B := ℂ)).toRingHom) ≫
        hW₀_aff.fromSpec := by
    simp only [e_sch, Iso.trans_hom, Category.assoc]
    dsimp only [e_P]
    rw [reassoc_of% he_to]
    change (pullbackSpecIso O B ℂ).symm.hom ≫ (toU ≫ Limits.pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom ιO))) = _
    erw [Limits.pullback.lift_fst, hfst_W, pullbackSpecIso_inv_fst_assoc]
    rfl
  have he_sch_snd : e_sch.hom ≫ W₁.ι ≫ p₂ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := O) (A := B) (B := ℂ)).toRingHom) := by
    simp only [e_sch, Iso.trans_hom, Category.assoc]
    dsimp only [e_P]
    rw [reassoc_of% he_to]
    change (pullbackSpecIso O B ℂ).symm.hom ≫ (toU ≫ Limits.pullback.snd (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom ιO))) = _
    erw [Limits.pullback.lift_snd, pullbackSpecIso_inv_snd]
    rfl
  have htop_W₁ : ⊤ ≤ W₁.ι ⁻¹ᵁ W₁ := fun p _ ↦ by
    rw [Scheme.Hom.mem_preimage, ← SetLike.mem_coe, ← Scheme.Opens.range_ι]
    exact ⟨p, rfl⟩
  let e_alg : Γ(Uℂ, W₁) →+* (B ⊗[O] ℂ) :=
    (W₁.ι.appLE W₁ ⊤ htop_W₁ ≫ e_sch.hom.appTop ≫
      (Scheme.ΓSpecIso (.of (B ⊗[O] ℂ))).hom).hom
  have eval_W₁_analytic : ∀ (x : Γ(Uℂ, W₁)),
      AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
        ofSection x (.of ℂ) (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w)))) z₀ := by
    intro x
    have hterms : ∀ t : B ⊗[O] ℂ, ∃ L : List (B × ℂ),
        ∀ (τ : HilbertHalfSpace F) (hτ : LandsIn (ηℂ τ) W₁),
          let pt := IsOpenImmersion.lift W₁.ι (ηℂ τ)
            (by
              rw [Scheme.Opens.range_ι]
              rintro _ ⟨w, rfl⟩
              exact Subsingleton.elim w (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ▸
                landsIn_iff_mem.mp hτ)
          (Spec.preimage (pt ≫ e_sch.inv)).hom t =
            (L.map fun bc ↦ bc.2 * ofSection bc.1 (.of ℂ) (X.ηU τ)).sum := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul b c =>
        refine ⟨[(b, c)], fun τ hτ ↦ ?_⟩
        let pt := IsOpenImmersion.lift W₁.ι (ηℂ τ)
          (by
            rw [Scheme.Opens.range_ι]
            rintro _ ⟨w, rfl⟩
            exact Subsingleton.elim w (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ▸
              landsIn_iff_mem.mp hτ)
        have hpt : pt ≫ W₁.ι = ηℂ τ := IsOpenImmersion.lift_fac _ _ _
        let ψ := Spec.preimage (pt ≫ e_sch.inv)
        have hψ : Spec.map ψ = pt ≫ e_sch.inv := Spec.map_preimage _
        have hb_eq : ψ.hom (b ⊗ₜ[O] 1) = ofSection b (.of ℂ) (X.ηU τ) := by
          have hinc : b ⊗ₜ[O] (1 : ℂ) =
              (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := B) (B := ℂ)) b := rfl
          have hspec : Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := B) (B := ℂ)).toRingHom ≫
              ψ) ≫ hW₀_aff.fromSpec = X.ηU τ := by
            rw [Spec.map_comp, Category.assoc, he_sch_fst.symm, hψ, Category.assoc,
              Iso.inv_hom_id_assoc, ← Category.assoc, hpt, rmBaseChangeEta_proj]
          rw [hinc]
          have h2 : ofSection b (.of ℂ) (Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := B) (B := ℂ)).toRingHom ≫
              ψ) ≫ hW₀_aff.fromSpec) = (CommRingCat.ofHom
                (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := B) (B := ℂ)).toRingHom ≫
                ψ).hom b := by
            rw [ofSection_map_fromSpec]
          rw [hspec] at h2
          exact h2.symm
        have hc_eq : ψ.hom ((1 : B) ⊗ₜ[O] c) = c := by
          have hinc : (1 : B) ⊗ₜ[O] c =
              (Algebra.TensorProduct.includeRight (R := O) (A := B) (B := ℂ)) c := rfl
          have hspec : Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := O) (A := B) (B := ℂ)).toRingHom ≫
              ψ) = 𝟙 (Spec (.of ℂ)) := by
            rw [Spec.map_comp, hψ, Category.assoc, ← he_sch_snd, Iso.inv_hom_id_assoc,
              ← Category.assoc, hpt, rmBaseChangeEta_over]
          rw [hinc]
          have h1 := ofSection_ΓSpecIso_inv (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := O) (A := B) (B := ℂ)).toRingHom ≫ ψ) c
          rw [hspec, ← Spec.map_id, ofSection_ΓSpecIso_inv] at h1
          simpa [CommRingCat.hom_comp] using h1.symm
        have htm : b ⊗ₜ[O] c = (b ⊗ₜ[O] (1 : ℂ)) * ((1 : B) ⊗ₜ[O] c) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change ψ.hom (b ⊗ₜ[O] c) = _
        rw [htm, map_mul, hb_eq, hc_eq, mul_comm]
        simp
      | add t₁ t₂ ht₁ ht₂ =>
        obtain ⟨L₁, hL₁⟩ := ht₁
        obtain ⟨L₂, hL₂⟩ := ht₂
        exact ⟨L₁ ++ L₂, fun τ hτ ↦ by simp [map_add, hL₁ τ hτ, hL₂ τ hτ]⟩
    obtain ⟨L, hL_eq⟩ := hterms (e_alg x)
    have h_ev : ∀ (τ : HilbertHalfSpace F), LandsIn (ηℂ τ) W₁ →
        ofSection x (.of ℂ) (ηℂ τ) =
          (L.map fun bc ↦ bc.2 * ofSection bc.1 (.of ℂ) (X.ηU τ)).sum := by
      intro τ hτ
      let pt := IsOpenImmersion.lift W₁.ι (ηℂ τ)
        (by
          rw [Scheme.Opens.range_ι]
          rintro _ ⟨w, rfl⟩
          exact Subsingleton.elim w (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ▸
            landsIn_iff_mem.mp hτ)
      have hpt : pt ≫ W₁.ι = ηℂ τ := IsOpenImmersion.lift_fac _ _ _
      let ψ := Spec.preimage (pt ≫ e_sch.inv)
      have hψ : Spec.map ψ = pt ≫ e_sch.inv := Spec.map_preimage _
      let x₁ : Γ(W₁.toScheme, ⊤) := W₁.ι.appLE W₁ ⊤ htop_W₁ x
      have hL_pt : (Spec.preimage (pt ≫ e_sch.inv)).hom (e_alg x) =
          (L.map fun bc ↦ bc.2 * ofSection bc.1 (.of ℂ) (X.ηU τ)).sum := hL_eq τ hτ
      have hinv_alg : e_sch.hom.appLE ⊤ ⊤ (Scheme.Hom.preimage_top e_sch.hom).ge x₁ =
          (Scheme.ΓSpecIso (.of (B ⊗[O] ℂ))).inv (e_alg x) := by
        change e_sch.hom.appTop x₁ =
          (Scheme.ΓSpecIso (.of (B ⊗[O] ℂ))).inv ((Scheme.ΓSpecIso (.of (B ⊗[O] ℂ))).hom
            (e_sch.hom.appTop x₁))
        exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (B ⊗[O] ℂ))).hom_inv_id _).symm
      rw [← hL_pt]
      change ofSection x (.of ℂ) (ηℂ τ) = ψ.hom (e_alg x)
      rw [← hpt, ← ofSection_appLE W₁.ι htop_W₁ x landsIn_top,
        show pt = Spec.map ψ ≫ e_sch.hom by
          rw [hψ, Category.assoc, Iso.inv_hom_id, Category.comp_id],
        ← ofSection_appLE e_sch.hom (Scheme.Hom.preimage_top e_sch.hom).ge x₁ landsIn_top,
        hinv_alg]
      exact ofSection_ΓSpecIso_inv ψ (e_alg x)
    have hW₀_near : ∀ᶠ z in 𝓝 z₀,
        LandsIn (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₀ :=
      (complex_analyticAt_of_ofSection_base (0 : B) hηW₀).1
    have hW₁_near : ∀ᶠ z in 𝓝 z₀,
        LandsIn (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₁ :=
      hW₀_near.mono fun z hz ↦ landsIn_iff_mem.mpr <| by
        have hcomp := congrArg (fun m : Spec (.of ℂ) ⟶ X.U_ab.toScheme ↦
            m (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
          (rmBaseChangeEta_proj X (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        change p₁ (ηℂ _ (IsLocalRing.closedPoint (CommRingCat.of ℂ))) =
          X.ηU _ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) at hcomp
        change p₁ (ηℂ _ (IsLocalRing.closedPoint (CommRingCat.of ℂ))) ∈ W₀
        rw [hcomp]
        exact landsIn_iff_mem.mp hz
    have hsum_an : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
        (L.map fun bc ↦ bc.2 *
          ofSection bc.1 (.of ℂ) (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)))).sum) z₀ := by
      clear hL_eq h_ev
      induction L with
      | nil => simpa using analyticAt_const
      | cons bc L ih =>
        have hterm : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
            bc.2 * ofSection bc.1 (.of ℂ) (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)))) z₀ :=
          AnalyticAt.mul analyticAt_const (complex_analyticAt_of_ofSection_base bc.1 hηW₀).2
        convert hterm.add ih using 1
        ext z
        simp [List.map_cons, List.sum_cons]
    exact hsum_an.congr (hW₁_near.mono fun z hz ↦ (h_ev _ hz).symm)
  have hf_an : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      ofSection f (.of ℂ) (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w)))) z₀ := eval_W₁_analytic f
  have hf_ne : ofSection f (.of ℂ) (ηℂ τ₀) ≠ 0 :=
    ((landsIn_basicOpen hηW₁ f).1 hηDf).ne_zero
  have hW₀_near : ∀ᶠ z in 𝓝 z₀,
      LandsIn (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₀ :=
    (complex_analyticAt_of_ofSection_base (0 : B) hηW₀).1
  have hW₁_near : ∀ᶠ z in 𝓝 z₀,
      LandsIn (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₁ :=
    hW₀_near.mono fun z hz ↦ landsIn_iff_mem.mpr <| by
      have hcomp := congrArg (fun m : Spec (.of ℂ) ⟶ X.U_ab.toScheme ↦
          m (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
        (rmBaseChangeEta_proj X (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      change p₁ (ηℂ _ (IsLocalRing.closedPoint (CommRingCat.of ℂ))) =
        X.ηU _ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) at hcomp
      change p₁ (ηℂ _ (IsLocalRing.closedPoint (CommRingCat.of ℂ))) ∈ W₀
      rw [hcomp]
      exact landsIn_iff_mem.mp hz
  have hf_cont : ContinuousAt (fun z : InfinitePlace F → ℂ ↦
      ofSection f (.of ℂ) (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w)))) z₀ :=
    hf_an.continuousAt
  have heq_z₀ : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  have hDf_near : ∀ᶠ z in 𝓝 z₀,
      LandsIn (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) Df := by
    filter_upwards [hW₁_near, hf_cont.eventually_ne (by simpa [heq_z₀] using hf_ne)] with z hz1 hzne
    exact (landsIn_basicOpen hz1 f).2 (Ne.isUnit hzne)
  let _ : Algebra Γ(Uℂ, W₁) Γ(Uℂ, Df) := (Uℂ.presheaf.map (homOfLE hDf_le_W₁).op).hom.toAlgebra
  have : IsLocalization.Away f Γ(Uℂ, Df) := hW₁_aff.isLocalization_basicOpen f
  let rDf : Γ(Uℂ, Df) := Uℂ.presheaf.map (homOfLE hDf_le_W).op r
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha_eq⟩ := IsLocalization.surj (Submonoid.powers f) rDf
  have ha_an := eval_W₁_analytic a
  have hfm_an := hf_an.pow m
  have hfm_ne : ofSection f (.of ℂ) (ηℂ τ₀) ^ m ≠ 0 := pow_ne_zero m hf_ne
  refine ⟨hDf_near.mono fun _ h ↦ h.mono hDf_le_W, ?_⟩
  refine (ha_an.div hfm_an (by simpa [heq_z₀] using hfm_ne)).congr ?_
  filter_upwards [hDf_near, hW₁_near] with z hzDf hzW₁
  rw [← ofSection_map r (homOfLE hDf_le_W).op hzDf]
  have hr_eq : ofSection rDf (.of ℂ) (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) *
      ofSection (Uℂ.presheaf.map (homOfLE hDf_le_W₁).op (f ^ m)) (.of ℂ)
        (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) =
      ofSection (Uℂ.presheaf.map (homOfLE hDf_le_W₁).op a) (.of ℂ)
        (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) := by
    have hmul := congrArg
      (fun u ↦ ofSection u (.of ℂ) (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w)))) ha_eq
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_ofHom, ofSection_eq hzDf,
      map_mul] using hmul
  rw [ofSection_map a (homOfLE hDf_le_W₁).op hzDf,
    ofSection_map (f ^ m) (homOfLE hDf_le_W₁).op hzDf,
    ofSection_eq hzW₁, map_pow, ← ofSection_eq hzW₁] at hr_eq
  have hden : ofSection f (.of ℂ) (ηℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) ^ m ≠ 0 :=
    pow_ne_zero m ((landsIn_basicOpen hzW₁ f).1 hzDf).ne_zero
  exact (eq_div_iff hden).mpr hr_eq |>.symm

end BaseChangeHalfSpace

end Lib.HilbertModularForms.Geometry.Engine
