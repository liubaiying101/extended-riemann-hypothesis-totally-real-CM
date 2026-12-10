module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitBaseClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.UncondDimBoundAux
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Affine Chart & Generators on `orbitBaseScheme M 𝔫 c₀` (`OrbitBaseChartGen`)

Constructs an affine open chart `W_Z ⊆ orbitBaseScheme M 𝔫 c₀` around any given complex point
`τ₀ : HilbertHalfSpace F`, with explicit `M.OGlob`-algebra generators `s ⟨j, t⟩` evaluating on
`orbitBaseClosure.point τ` to `rmAugNullCoords` ratios.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits MvPolynomial
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  New New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section OrbitBaseChartGen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Affine chart data around `τ₀` on `orbitBaseScheme M 𝔫 c₀`. -/
structure OrbitBaseChartGenData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (τ₀ : HilbertHalfSpace F) where
  t₀ : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2
  W_Z : (orbitBaseScheme M 𝔫 c₀).Opens
  hW_Z_aff : IsAffineOpen W_Z
  hW_Z_pt : LandsIn ((orbitBaseClosure M 𝔫 c₀).point τ₀).left W_Z
  s : (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2) →
    Γ(orbitBaseScheme M 𝔫 c₀, W_Z)
  hs_adjoin :
    letI : Algebra M.OGlob Γ(orbitBaseScheme M 𝔫 c₀, W_Z) :=
      ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
        (orbitBaseBase M 𝔫 c₀).appLE ⊤ W_Z (fun _ _ ↦ trivial)).hom.toAlgebra
    Algebra.adjoin M.OGlob (Set.range s) = ⊤
  hs_eval : ∀ (τ : HilbertHalfSpace F),
    LandsIn ((orbitBaseClosure M 𝔫 c₀).point τ).left W_Z →
    ∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2),
      rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
          (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (t₀ j) ≠ 0 ∧
        ofSection (s ⟨j, t⟩) (.of ℂ) ((orbitBaseClosure M 𝔫 c₀).point τ).left =
          rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
            (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) t /
          rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
            (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (t₀ j)

private lemma mem_finsetInf_opens_Z {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (U : α → Z.Opens) (x : Z) : x ∈ s.inf U ↔ ∀ a ∈ s, x ∈ U a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => rw [Finset.inf_insert, TopologicalSpace.Opens.mem_inf, ih]; simp

private lemma happ_congr_Z {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) {U V}
    (h1 : V ≤ f₁ ⁻¹ᵁ U) (h2 : V ≤ f₂ ⁻¹ᵁ U) (x : Γ(Y, U)) :
    f₁.appLE U V h1 x = f₂.appLE U V h2 x := by
  subst hf; rfl

/-- Constructs `OrbitBaseChartGenData M 𝔫 c₀ τ₀` for any `τ₀ : HilbertHalfSpace F`. -/
theorem exists_orbitBaseChartGenData (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (τ₀ : HilbertHalfSpace F) :
    Nonempty (OrbitBaseChartGenData M 𝔫 c₀ τ₀) := by
  classical
  let C := orbitBaseClosure M 𝔫 c₀
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let C0 (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := M.C0_aug (orbitClass 𝔫 c₀ j.2)
  have hlands_ex (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      ∃ t : OrbitBaseFactorType M 𝔫 c₀ j.2,
        LandsIn ((C0 j).point (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)).left ((rmAugC0Bundle (C0 j)).opens t) :=
    (rmAugC0Bundle (C0 j)).exists_landsIn _
  choose t₀ ht₀_lands using hlands_ex
  have hch (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :=
    (isProjEmbedding_rmAugC0Bundle (C0 j)).exists_affine_chart (t₀ j)
  let U_fac (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := (rmAugC0Bundle (C0 j)).opens (t₀ j)
  have hU_fac_aff (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : IsAffineOpen (U_fac j) := (hch j).choose
  let π_fac (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      MvPolynomial (OrbitBaseFactorType M 𝔫 c₀ j.2) M.OGlob →+* Γ((C0 j).scheme.left, U_fac j) :=
    (hch j).choose_spec.choose
  have hπ_surj (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : Function.Surjective (π_fac j) :=
    (hch j).choose_spec.choose_spec.1
  have hπ_C (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : ∀ r : M.OGlob, π_fac j (MvPolynomial.C r) =
      (C0 j).scheme.hom.appLE ⊤ (U_fac j) (fun _ _ ↦ trivial) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r) := by
    intro r
    have hfrom : (hU_fac_aff j).fromSpec ≫ (C0 j).scheme.hom =
        Spec.map (CommRingCat.ofHom (((C0 j).scheme.hom.appLE ⊤ (U_fac j) (fun _ _ ↦ trivial)).hom.comp
          (Scheme.ΓSpecIso (.of M.OGlob)).inv.hom)) := by
      rw [← (hU_fac_aff j).isoSpec_inv_ι]
      apply AlgebraicGeometry.ext_to_Spec
      change (Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
          ((hU_fac_aff j).isoSpec.inv ≫ (U_fac j).ι ≫ (C0 j).scheme.hom).appTop =
        (Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
          (Spec.map (CommRingCat.ofHom (((C0 j).scheme.hom.appLE ⊤ (U_fac j) (fun _ _ ↦ trivial)).hom.comp
            (Scheme.ΓSpecIso (.of M.OGlob)).inv.hom))).appTop
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, (hU_fac_aff j).isoSpec_inv_appTop,
        ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, ← Category.assoc]
      congr 1; apply CommRingCat.hom_ext; ext c
      change ((C0 j).scheme.left.presheaf.map (homOfLE (x := (U_fac j).ι ''ᵁ ⊤) le_top).op ≫
          (C0 j).scheme.left.presheaf.map (eqToHom (U_fac j).ι_image_top.symm).op)
          ((C0 j).scheme.hom.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv c)) =
        (C0 j).scheme.left.presheaf.map (homOfLE (by simp : U_fac j ≤ _)).op
          ((C0 j).scheme.hom.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv c))
      rw [← Functor.map_comp]; rfl
    have heq : Spec.map (CommRingCat.ofHom ((π_fac j).comp MvPolynomial.C)) =
        Spec.map (CommRingCat.ofHom (((C0 j).scheme.hom.appLE ⊤ (U_fac j) (fun _ _ ↦ trivial)).hom.comp
          (Scheme.ΓSpecIso (.of M.OGlob)).inv.hom)) :=
      (hch j).choose_spec.choose_spec.2.1.trans hfrom
    have hpre := congrArg (fun f : Spec (.of Γ((C0 j).scheme.left, U_fac j)) ⟶ Spec (.of M.OGlob) ↦
        (Scheme.ΓSpecIso (.of Γ((C0 j).scheme.left, U_fac j))).hom
          (f.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))) heq
    dsimp only at hpre
    have hnat (g : M.OGlob →+* Γ((C0 j).scheme.left, U_fac j)) :
        (Scheme.ΓSpecIso (.of Γ((C0 j).scheme.left, U_fac j))).hom
          ((Spec.map (CommRingCat.ofHom g)).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) = g r := by
      rw [← ConcreteCategory.comp_apply, Scheme.ΓSpecIso_naturality, ConcreteCategory.comp_apply]
      change g ((Scheme.ΓSpecIso (.of M.OGlob)).hom ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) = g r
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    rw [hnat, hnat] at hpre
    exact hpre
  have hπ_ev (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : ∀ {A : CommRingCat} {t : Spec A ⟶ (C0 j).scheme.left},
      LandsIn t (U_fac j) → ∀ Q, ofSection (π_fac j Q) A t =
        MvPolynomial.eval₂Hom (CommRingCat.Hom.hom (Spec.preimage (t ≫ (C0 j).scheme.hom)))
          (fun t' ↦ (rmAugC0Bundle (C0 j)).transition (t₀ j) t' A t) Q :=
    (hch j).choose_spec.choose_spec.2.2
  let V_prod : (∏ᶜ orbitBaseTarget M 𝔫 c₀).left.Opens :=
    Finset.univ.inf fun j ↦ (Pi.π (orbitBaseTarget M 𝔫 c₀) j).left ⁻¹ᵁ U_fac j
  obtain ⟨hV_prod_aff, hV_prod_gen⟩ :=
    isAffineOpen_pi_inf_opens (orbitBaseTarget M 𝔫 c₀) U_fac hU_fac_aff
  let ι : orbitBaseScheme M 𝔫 c₀ ⟶ (∏ᶜ orbitBaseTarget M 𝔫 c₀).left := C.incl.left
  let W_Z : (orbitBaseScheme M 𝔫 c₀).Opens := ι ⁻¹ᵁ V_prod
  have hW_Z_aff : IsAffineOpen W_Z := hV_prod_aff.preimage ι
  have hW_Z_le (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : W_Z ≤ (C.proj j).left ⁻¹ᵁ U_fac j :=
    fun x hx ↦ (mem_finsetInf_opens_Z Finset.univ _ (ι x)).mp hx j (Finset.mem_univ j)
  have hW_Z_pt : LandsIn (C.point τ₀).left W_Z := by
    intro z _
    change ι ((C.point τ₀).left z) ∈ V_prod
    rw [mem_finsetInf_opens_Z]
    intro j _
    change ((C.point τ₀).left ≫ (C.proj j).left) z ∈ U_fac j
    rw [← Over.comp_left, ReducedClosure.point_comp_proj]
    exact ht₀_lands j trivial
  let s : (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2) →
      Γ(orbitBaseScheme M 𝔫 c₀, W_Z) :=
    fun ⟨j, t⟩ ↦ (C.proj j).left.appLE (U_fac j) W_Z (hW_Z_le j) (π_fac j (MvPolynomial.X t))
  have hs_adjoin :
      letI : Algebra M.OGlob Γ(orbitBaseScheme M 𝔫 c₀, W_Z) :=
        ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
          (orbitBaseBase M 𝔫 c₀).appLE ⊤ W_Z (fun _ _ ↦ trivial)).hom.toAlgebra
      Algebra.adjoin M.OGlob (Set.range s) = ⊤ := by
    let P_prod := ∏ᶜ orbitBaseTarget M 𝔫 c₀
    let baseHom : M.OGlob →+* Γ(orbitBaseScheme M 𝔫 c₀, W_Z) :=
      ((orbitBaseBase M 𝔫 c₀).appLE ⊤ W_Z (fun _ _ ↦ trivial)).hom.comp
        (Scheme.ΓSpecIso (.of M.OGlob)).inv.hom
    let : Algebra M.OGlob Γ(P_prod.left, V_prod) :=
      ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ P_prod.hom.appLE ⊤ V_prod (fun _ _ ↦ trivial)).hom.toAlgebra
    let : Algebra M.OGlob Γ(orbitBaseScheme M 𝔫 c₀, W_Z) := baseHom.toAlgebra
    let ιAlg : Γ(P_prod.left, V_prod) →ₐ[M.OGlob] Γ(orbitBaseScheme M 𝔫 c₀, W_Z) :=
      { (ι.app V_prod).hom with
        commutes' := fun o ↦ by
          change (ι.app V_prod) (P_prod.hom.appLE ⊤ V_prod (fun _ _ ↦ trivial)
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)) = baseHom o
          rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply]
          have hcomp := Scheme.Hom.appLE_comp_appLE ι P_prod.hom ⊤ V_prod (ι ⁻¹ᵁ V_prod)
            (fun _ _ ↦ trivial) le_rfl
          rw [hcomp]; exact happ_congr_Z C.incl.w _ _ _ }
    let S_img : Subalgebra M.OGlob Γ(orbitBaseScheme M 𝔫 c₀, W_Z) :=
      Algebra.adjoin M.OGlob (Set.range s)
    have hfac_mem (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (a : Γ((C0 j).scheme.left, U_fac j)) :
        ιAlg ((Pi.π (orbitBaseTarget M 𝔫 c₀) j).left.appLE (U_fac j) V_prod
          (Finset.inf_le (f := fun l ↦ (Pi.π (orbitBaseTarget M 𝔫 c₀) l).left ⁻¹ᵁ U_fac l)
            (Finset.mem_univ j)) a) ∈ S_img := by
      have happ : ιAlg ((Pi.π (orbitBaseTarget M 𝔫 c₀) j).left.appLE (U_fac j) V_prod
            (Finset.inf_le (f := fun l ↦ (Pi.π (orbitBaseTarget M 𝔫 c₀) l).left ⁻¹ᵁ U_fac l)
              (Finset.mem_univ j)) a) =
          (C.proj j).left.appLE (U_fac j) W_Z (hW_Z_le j) a := by
        change (ι.app V_prod) _ = _; rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE]; rfl
      rw [happ]
      obtain ⟨Q, hQ⟩ := hπ_surj j a
      rw [← hQ]; clear hQ happ
      induction Q using MvPolynomial.induction_on with
      | C o =>
        rw [hπ_C j o, ← ConcreteCategory.comp_apply]
        have hcomp := Scheme.Hom.appLE_comp_appLE (C.proj j).left (C0 j).scheme.hom
          ⊤ (U_fac j) W_Z (fun _ _ ↦ trivial) (hW_Z_le j)
        rw [hcomp, happ_congr_Z (C.proj j).w _ _ _]
        exact S_img.algebraMap_mem o
      | add p q hp hq => rw [map_add, map_add]; exact S_img.add_mem hp hq
      | mul_X p t hp =>
        rw [map_mul, map_mul]
        exact S_img.mul_mem hp (Algebra.subset_adjoin ⟨⟨j, t⟩, rfl⟩)
    exact eq_top_iff.mpr fun sec _ ↦ by
      obtain ⟨t, rfl⟩ := ι.app_surjective V_prod hV_prod_aff sec
      have hle : Algebra.adjoin M.OGlob (⋃ j, Set.range fun a ↦
            (Pi.π (orbitBaseTarget M 𝔫 c₀) j).left.appLE (U_fac j) V_prod
              (Finset.inf_le (f := fun l ↦ (Pi.π (orbitBaseTarget M 𝔫 c₀) l).left ⁻¹ᵁ U_fac l)
                (Finset.mem_univ j)) a) ≤ S_img.comap ιAlg :=
        Algebra.adjoin_le (by rintro _ ⟨_, ⟨k, rfl⟩, a, rfl⟩; exact hfac_mem k a)
      exact hle (by rw [hV_prod_gen]; trivial)
  have hs_eval (τ : HilbertHalfSpace F) (hτ : LandsIn (C.point τ).left W_Z)
      (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2) :
      rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
          (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (t₀ j) ≠ 0 ∧
        ofSection (s ⟨j, t⟩) (.of ℂ) (C.point τ).left =
          rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
            (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) t /
          rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
            (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (t₀ j) := by
    let c_j := orbitClass 𝔫 c₀ j.2
    let τ_j := orbitElem M 𝔫 c₀ j.1 j.2 • τ
    have hcomp : (C.point τ).left ≫ (C.proj j).left = ((C0 j).point τ_j).left :=
      congrArg Over.Hom.left (ReducedClosure.point_comp_proj C τ j)
    have hlands_j : LandsIn ((C0 j).point τ_j).left (U_fac j) := by
      rw [← hcomp]; exact fun z _ ↦ hW_Z_le j (hτ trivial)
    have hcoords : (rmAugC0Bundle (C0 j)).IsHomogeneousCoords ((C0 j).point τ_j).left
        (rmAugNullCoords (P.t c_j) (M.e c_j) 1 (M.r c_j) τ_j) := by
      dsimp only [rmAugC0Bundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C0 j).point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords (P.t c_j) (M.he c_j) odd_one
        (M.hr c_j) (by have := M.hr3 c_j; omega) M.ιO τ_j
    have hu : IsUnit (rmAugNullCoords (P.t c_j) (M.e c_j) 1 (M.r c_j) τ_j (t₀ j)) :=
      (hcoords.landsIn_iff_isUnit (t₀ j)).mp hlands_j
    refine ⟨hu.ne_zero, ?_⟩
    dsimp only [s]
    rw [ofSection_appLE (C.proj j).left (hW_Z_le j) (π_fac j (MvPolynomial.X t)) hτ,
      hcomp, hπ_ev j hlands_j (MvPolynomial.X t)]
    simp only [MvPolynomial.eval₂Hom_X']
    simpa only [Ring.inverse_eq_inv', div_eq_mul_inv] using
      hcoords.transition_eq_mul_inverse hu t
  exact ⟨⟨t₀, W_Z, hW_Z_aff, hW_Z_pt, s, hs_adjoin, hs_eval⟩⟩

/-- Open neighborhood of `τ₁` where `(orbitBaseClosure.point (g_q • z)).left` lands in `W_Z`. -/
lemma landsIn_orbitBaseChart_nhd (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {τ₀ τ₁ : HilbertHalfSpace F}
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (ch : OrbitBaseChartGenData M 𝔫 c₀ τ₀)
    (hlands : LandsIn ((orbitBaseClosure M 𝔫 c₀).point (g_q • τ₁)).left ch.W_Z) :
    ∀ᶠ z in 𝓝 (fun w ↦ (τ₁ w : ℂ)),
      LandsIn ((orbitBaseClosure M 𝔫 c₀).point
        (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.W_Z := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hτ₁ : (fun v ↦ UpperHalfPlane.ofComplex (τ₁ v : ℂ)) = τ₁ :=
    funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ v).im_pos
  have hmob_τ₁ : mob (fun w ↦ (τ₁ w : ℂ)) = fun w ↦ ((g_q • τ₁) w : ℂ) := by
    funext w; dsimp only [mob]; rw [hτ₁]
  have hhol := (holomorphicAt_orbitBaseClosure_point M 𝔫 c₀ (τ₀ := mob fun w ↦ (τ₁ w : ℂ))
    (fun w ↦ by rw [hmob_τ₁]; exact ((g_q • τ₁) w).im_pos)).comp (g := mob)
      (analyticAt_gl2Plus_mobius hg_q fun w ↦ (τ₁ w).im_pos)
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((orbitBaseClosure M 𝔫 c₀).point
        (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left) =
      (fun z ↦ ((orbitBaseClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) ∘
        mob := by
    funext z; dsimp only [Function.comp_apply, mob]
    congr 2; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos
      ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v) : HilbertHalfSpace F) w).im_pos).symm
  have hlands' : LandsIn ((fun z ↦ ((orbitBaseClosure M 𝔫 c₀).point
      (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) (mob fun w ↦ (τ₁ w : ℂ))) ch.W_Z := by
    rw [hmob_τ₁]
    dsimp only
    have hgτ : (fun w ↦ UpperHalfPlane.ofComplex ((g_q • τ₁) w : ℂ)) = g_q • τ₁ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((g_q • τ₁) w).im_pos
    rwa [hgτ]
  have hres := (hhol (isRegularOn_ofSection (0 : Γ(orbitBaseScheme M 𝔫 c₀, ch.W_Z))) hlands').1
  exact hres.mono fun z hz ↦ by
    have hfz := congrFun hcomp z
    dsimp only [Function.comp_apply] at hfz
    rwa [hfz]

end OrbitBaseChartGen

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
