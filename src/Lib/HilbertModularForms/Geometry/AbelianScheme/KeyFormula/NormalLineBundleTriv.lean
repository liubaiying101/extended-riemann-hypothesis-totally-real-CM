module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.StalkGeneric
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-!
# Normal-Scheme Line Bundle Isomorphism from Order-Zero Generic-Stalk Equivalence (Link 6)

Proves `nonempty_iso_of_genericEquiv_ord_zero`: on a locally Noetherian integral normal scheme `S`,
a `K`-linear equivalence `Ψ : P_η ≃ₗ[K] Q_η` between generic stalks of invertible sheaves whose
ratio at every codimension-one point `y` has order `0` glues to a global isomorphism `P ≅ Q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section NormalLineBundle

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S] [IsNormalScheme S]

omit [IsLocallyNoetherian S] [IsNormalScheme S] in
/-- On an integral scheme `S`, the germ map `Γ(Q, U) → Q_η` is injective for any invertible sheaf
`Q` and any nonempty open `U`. -/
lemma germ_genericPoint_injective_of_isInvertible (Q : InvertibleSheaf S)
    {U : S.Opens} [Nonempty U] :
    Function.Injective (Q.obj.presheaf.germ U (genericPoint S)
      (genericPoint_mem_of_nonempty U)) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.section_ext ⟨Q.obj.presheaf, Q.obj.isSheaf⟩ U s 0 fun x hxU ↦ ?_
  obtain ⟨V, t, hxV⟩ := Q.obj.exists_mem_trivialization x
  let W : S.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hηW : genericPoint S ∈ W := genericPoint_mem_of_nonempty W
  let iU : W ⟶ U := homOfLE inf_le_left
  let iV : W ⟶ V := homOfLE inf_le_right
  let sW : Γ(Q.obj, W) := Q.obj.presheaf.map iU.op s
  let rW : Γ(S, W) := trivializationCoordinate Q.obj t iV sW
  have hsW : sW = rW • Q.obj.presheaf.map iV.op (trivializationGenerator Q.obj t) :=
    eq_trivializationCoordinate_smul_map_trivializationGenerator Q.obj t iV sW
  have hgerm0 : Q.obj.presheaf.germ W (genericPoint S) hηW sW = 0 := by
    rw [TopCat.Presheaf.germ_res_apply Q.obj.presheaf iU (genericPoint S) hηW s]; exact hs
  rw [hsW, Q.obj.germ_smul, TopCat.Presheaf.germ_res_apply] at hgerm0
  have hspan := span_germ_trivializationGenerator Q.obj (genericPoint S) t hηW.2
  have hbij := bijective_toSpanSingleton_of_span_eq_top Q.obj (genericPoint S) hspan
  have hrη : S.presheaf.germ W (genericPoint S) hηW rW = 0 :=
    hbij.1 (by simpa [LinearMap.toSpanSingleton_apply] using hgerm0)
  have hrW0 : rW = 0 := S.germToFunctionField_injective W (hrη.trans (map_zero _).symm)
  have hsW0 : sW = 0 := by rw [hsW, hrW0, zero_smul]
  rw [← Q.obj.presheaf.germ_res_apply iU x hxW s]
  change Q.obj.presheaf.germ W x hxW sW = Q.obj.presheaf.germ U x hxU 0
  rw [hsW0, map_zero, map_zero]

/-- **Normal-scheme line bundle isomorphism from an order-zero generic-stalk equivalence:**
if `Ψ : P_η ≃ₗ[K] Q_η` sends a local basis at every codimension-one point `y` to an order-zero
multiple of a local basis of `Q_y`, then `P.obj ≅ Q.obj` globally on `S`. -/
theorem nonempty_iso_of_genericEquiv_ord_zero (P Q : InvertibleSheaf S)
    (Ψ : P.obj.presheaf.stalk (genericPoint S) ≃ₗ[S.functionField]
      Q.obj.presheaf.stalk (genericPoint S))
    (hord : ∀ (y : CodimensionOnePoint S)
      (eP : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (P.obj.presheaf.stalk (y : S)))
      (eQ : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (Q.obj.presheaf.stalk (y : S))),
      ∃ c : S.functionField, c ≠ 0 ∧
        Ψ (stalkToGeneric P.obj (y : S) (eP 0)) = c • stalkToGeneric Q.obj (y : S) (eQ 0) ∧
        S.ord c (y : S) = 0) :
    Nonempty (P.obj ≅ Q.obj) := by
  have hloc (x : S) : ∃ (VP VQ : S.Opens) (hxP : x ∈ VP) (hxQ : x ∈ VQ)
      (tP : SheafOfModules.free (R := S.ringCatSheaf.over VP) PUnit ≅ P.obj.over VP)
      (tQ : SheafOfModules.free (R := S.ringCatSheaf.over VQ) PUnit ≅ Q.obj.over VQ)
      (u : Γ(S, VP ⊓ VQ)ˣ),
      letI : Nonempty (VP ⊓ VQ : S.Opens) := ⟨⟨x, hxP, hxQ⟩⟩
      letI : Nonempty VP := ⟨⟨x, hxP⟩⟩
      letI : Nonempty VQ := ⟨⟨x, hxQ⟩⟩
      Ψ (P.obj.presheaf.germ VP (genericPoint S) (genericPoint_mem_of_nonempty VP)
          (trivializationGenerator P.obj tP)) =
        S.germToFunctionField (VP ⊓ VQ) (u : Γ(S, VP ⊓ VQ)) •
          Q.obj.presheaf.germ VQ (genericPoint S) (genericPoint_mem_of_nonempty VQ)
            (trivializationGenerator Q.obj tQ) := by
    obtain ⟨VP, tP, hxP⟩ := P.obj.exists_mem_trivialization x
    obtain ⟨VQ, tQ, hxQ⟩ := Q.obj.exists_mem_trivialization x
    let U : S.Opens := VP ⊓ VQ
    have hxU : x ∈ U := ⟨hxP, hxQ⟩
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    have : Nonempty VP := ⟨⟨x, hxP⟩⟩
    have : Nonempty VQ := ⟨⟨x, hxQ⟩⟩
    have hηP : genericPoint S ∈ VP := genericPoint_mem_of_nonempty VP
    have hηQ : genericPoint S ∈ VQ := genericPoint_mem_of_nonempty VQ
    let gP := P.obj.presheaf.germ VP (genericPoint S) hηP (trivializationGenerator P.obj tP)
    let gQ := Q.obj.presheaf.germ VQ (genericPoint S) hηQ (trivializationGenerator Q.obj tQ)
    have hbijQ := bijective_toSpanSingleton_of_span_eq_top Q.obj (genericPoint S)
      (span_germ_trivializationGenerator Q.obj (genericPoint S) tQ hηQ)
    obtain ⟨f, hf⟩ := hbijQ.2 (Ψ gP)
    have hbijP := bijective_toSpanSingleton_of_span_eq_top P.obj (genericPoint S)
      (span_germ_trivializationGenerator P.obj (genericPoint S) tP hηP)
    have hf_ne : f ≠ 0 := by
      intro hf0
      have h0 : Ψ gP = 0 := by rw [← hf, hf0, map_zero]
      have hgP0 : gP = 0 := Ψ.injective (h0.trans (map_zero Ψ).symm)
      exact one_ne_zero (hbijP.1 (by simpa [LinearMap.toSpanSingleton_apply] using hgP0))
    have hf_ord : ∀ (y : CodimensionOnePoint S), (y : S) ∈ U → S.ord f (y : S) = 0 := by
      intro y hyU
      let gPy := P.obj.presheaf.germ VP (y : S) hyU.1 (trivializationGenerator P.obj tP)
      let gQy := Q.obj.presheaf.germ VQ (y : S) hyU.2 (trivializationGenerator Q.obj tQ)
      have hbP := bijective_toSpanSingleton_of_span_eq_top P.obj (y : S)
        (span_germ_trivializationGenerator P.obj (y : S) tP hyU.1)
      have hbQ := bijective_toSpanSingleton_of_span_eq_top Q.obj (y : S)
        (span_germ_trivializationGenerator Q.obj (y : S) tQ hyU.2)
      let eP : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (P.obj.presheaf.stalk (y : S)) :=
        Module.Basis.ofEquivFun ((LinearEquiv.ofBijective _ hbP).symm.trans
          (LinearEquiv.funUnique (Fin 1) (S.presheaf.stalk (y : S)) _).symm)
      let eQ : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (Q.obj.presheaf.stalk (y : S)) :=
        Module.Basis.ofEquivFun ((LinearEquiv.ofBijective _ hbQ).symm.trans
          (LinearEquiv.funUnique (Fin 1) (S.presheaf.stalk (y : S)) _).symm)
      have heP0 : eP 0 = gPy :=
        (LinearEquiv.ofBijective _ hbP).symm.injective (by simp [eP, gPy, LinearMap.toSpanSingleton_apply])
      have heQ0 : eQ 0 = gQy :=
        (LinearEquiv.ofBijective _ hbQ).symm.injective (by simp [eQ, gQy, LinearMap.toSpanSingleton_apply])
      obtain ⟨c, _, hc, hcord⟩ := hord y eP eQ
      rw [heP0, heQ0, stalkToGeneric_germ, stalkToGeneric_germ] at hc
      have hfc : f = c := hbijQ.1 (by simpa [LinearMap.toSpanSingleton_apply] using hf.trans hc)
      rw [hfc]; exact hcord
    obtain ⟨u, hu⟩ := Scheme.exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed
      (U := U) (fun y _ ↦ IsNormalScheme.isIntegrallyClosed_stalk y) (f := Units.mk0 f hf_ne) hf_ord
    rw [Units.val_mk0] at hu
    refine ⟨VP, VQ, hxP, hxQ, tP, tQ, u, ?_⟩
    change Ψ gP = S.germToFunctionField U (u : Γ(S, U)) • gQ
    rw [hu, ← hf, LinearMap.toSpanSingleton_apply]
  choose VP VQ hxP hxQ tP tQ u hu using hloc
  let U (x : S) : S.Opens := VP x ⊓ VQ x
  have hxU (x : S) : x ∈ U x := ⟨hxP x, hxQ x⟩
  have hglue (W : S.Opens) (s : Γ(P.obj, W)) :
      ∃! t : Γ(Q.obj, W), ∀ (x : W),
        Q.obj.presheaf.map (homOfLE (inf_le_left : W ⊓ U x ≤ W)).op t =
          (S.presheaf.map (homOfLE (inf_le_right : W ⊓ U x ≤ U x)).op (u x : Γ(S, U x)) *
            trivializationCoordinate P.obj (tP x) (homOfLE (inf_le_right.trans inf_le_left))
              (P.obj.presheaf.map (homOfLE inf_le_left).op s)) •
            Q.obj.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op
              (trivializationGenerator Q.obj (tQ x)) := by
    let V (x : W) : S.Opens := W ⊓ U x
    let sec (x : W) : Γ(Q.obj, V x) :=
      (S.presheaf.map (homOfLE (inf_le_right : V x ≤ U x)).op (u x : Γ(S, U x)) *
        trivializationCoordinate P.obj (tP x) (homOfLE (inf_le_right.trans inf_le_left))
          (P.obj.presheaf.map (homOfLE inf_le_left).op s)) •
        Q.obj.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op
          (trivializationGenerator Q.obj (tQ x))
    have hsec_η (x : W) :
        letI : Nonempty (V x) := ⟨⟨x.1, x.2, hxU x.1⟩⟩
        letI : Nonempty W := ⟨⟨x.1, x.2⟩⟩
        Q.obj.presheaf.germ (V x) (genericPoint S) (genericPoint_mem_of_nonempty (V x)) (sec x) =
          Ψ (P.obj.presheaf.germ W (genericPoint S) (genericPoint_mem_of_nonempty W) s) := by
      have : Nonempty (V x) := ⟨⟨x.1, x.2, hxU x.1⟩⟩
      have : Nonempty (U x) := ⟨⟨x.1, hxU x.1⟩⟩
      have : Nonempty (VP x) := ⟨⟨x.1, hxP x.1⟩⟩
      have : Nonempty (VQ x) := ⟨⟨x.1, hxQ x.1⟩⟩
      have hηV : genericPoint S ∈ V x := genericPoint_mem_of_nonempty (V x)
      have hsV := eq_trivializationCoordinate_smul_map_trivializationGenerator P.obj (tP x)
        (homOfLE (inf_le_right.trans inf_le_left : V x ≤ VP x))
        (P.obj.presheaf.map (homOfLE inf_le_left).op s)
      have hgermP : P.obj.presheaf.germ W (genericPoint S) hηV.1 s =
          S.presheaf.germ (V x) (genericPoint S) hηV
            (trivializationCoordinate P.obj (tP x) (homOfLE (inf_le_right.trans inf_le_left))
              (P.obj.presheaf.map (homOfLE inf_le_left).op s)) •
          P.obj.presheaf.germ (VP x) (genericPoint S) hηV.2.1
            (trivializationGenerator P.obj (tP x)) := by
        conv_lhs => rw [← P.obj.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint S) hηV s, hsV]
        rw [P.obj.germ_smul, TopCat.Presheaf.germ_res_apply]
      rw [hgermP, LinearEquiv.map_smul, hu x, smul_smul, mul_comm]
      dsimp only [sec]
      rw [Q.obj.germ_smul, map_mul, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply]
    have hcov : ⨆ x : W, V x = W := le_antisymm (iSup_le fun _ ↦ inf_le_left)
      fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hy, hxU y⟩
    have hcomp : ∀ x₁ x₂ : W,
        Q.obj.presheaf.map (homOfLE (inf_le_left : V x₁ ⊓ V x₂ ≤ V x₁)).op (sec x₁) =
        Q.obj.presheaf.map (homOfLE (inf_le_right : V x₁ ⊓ V x₂ ≤ V x₂)).op (sec x₂) := by
      intro x₁ x₂
      by_cases hne : Nonempty (V x₁ ⊓ V x₂ : S.Opens)
      · have := hne
        apply germ_genericPoint_injective_of_isInvertible Q
        rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hsec_η x₁, hsec_η x₂]
      · refine TopCat.Presheaf.section_ext ⟨Q.obj.presheaf, Q.obj.isSheaf⟩ _ _ _ fun z hz ↦ ?_
        exact False.elim (hne ⟨⟨z, hz⟩⟩)
    exact TopCat.Sheaf.existsUnique_gluing'
      (⟨Q.obj.presheaf, Q.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat S) V W (fun _ ↦ homOfLE inf_le_left)
      (by rw [hcov]) sec fun x₁ x₂ ↦ hcomp x₁ x₂
  let φ_app (W : S.Opens) (s : Γ(P.obj, W)) : Γ(Q.obj, W) := (hglue W s).choose
  have hφ_spec (W : S.Opens) (s : Γ(P.obj, W)) (x : W) :
      Q.obj.presheaf.map (homOfLE (inf_le_left : W ⊓ U x ≤ W)).op (φ_app W s) =
        (S.presheaf.map (homOfLE (inf_le_right : W ⊓ U x ≤ U x)).op (u x : Γ(S, U x)) *
          trivializationCoordinate P.obj (tP x) (homOfLE (inf_le_right.trans inf_le_left))
            (P.obj.presheaf.map (homOfLE inf_le_left).op s)) •
          Q.obj.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op
            (trivializationGenerator Q.obj (tQ x)) :=
    (hglue W s).choose_spec.1 x
  have hφ_uniq (W : S.Opens) (s : Γ(P.obj, W)) (t : Γ(Q.obj, W))
      (ht : ∀ x : W, Q.obj.presheaf.map (homOfLE (inf_le_left : W ⊓ U x ≤ W)).op t = _) :
      φ_app W s = t :=
    ((hglue W s).choose_spec.2 t ht).symm
  let φ : P.obj ⟶ Q.obj :=
    ⟨{ app := fun W ↦ ModuleCat.ofHom
        { toFun := fun (s : Γ(P.obj, W.unop)) ↦ φ_app W.unop s
          map_add' := fun (s₁ s₂ : Γ(P.obj, W.unop)) ↦ by
            refine hφ_uniq W.unop (s₁ + s₂) (φ_app W.unop s₁ + φ_app W.unop s₂) fun x ↦ ?_
            rw [map_add, hφ_spec, hφ_spec, map_add, map_add, mul_add, add_smul]
          map_smul' := fun (r : Γ(S, W.unop)) (s : Γ(P.obj, W.unop)) ↦ by
            refine hφ_uniq W.unop (r • s) (r • φ_app W.unop s) fun x ↦ ?_
            rw [Q.obj.map_smul, hφ_spec, P.obj.map_smul, LinearEquiv.map_smul, smul_eq_mul,
              smul_smul]; congr 1; ring }
       naturality := fun {W₁ W₂} i ↦ by
        ext s
        refine hφ_uniq W₂.unop (P.obj.presheaf.map i s) (Q.obj.presheaf.map i (φ_app W₁.unop s))
          fun x ↦ ?_
        have hle : W₂.unop ⊓ U x ≤ W₁.unop ⊓ U x :=
          inf_le_inf i.unop.le le_rfl
        let s' : Γ(P.obj, W₁.unop) := s
        have h1 := congrArg (Q.obj.presheaf.map (homOfLE hle).op)
          (hφ_spec W₁.unop s' ⟨x.1, i.unop.le x.2⟩)
        rw [← Q.obj.presheaf.map_comp_apply, Q.obj.map_smul, map_mul, ← S.presheaf.map_comp_apply,
          ← Q.obj.presheaf.map_comp_apply] at h1
        rw [← Q.obj.presheaf.map_comp_apply]
        have hcoord := trivializationCoordinate_map P.obj (tP x.1)
          (homOfLE (inf_le_right.trans inf_le_left))
          (homOfLE hle) (P.obj.presheaf.map (homOfLE inf_le_left).op s')
        have hP : P.obj.presheaf.map (homOfLE inf_le_left).op (P.obj.presheaf.map i s') =
            P.obj.presheaf.map (homOfLE hle).op (P.obj.presheaf.map (homOfLE inf_le_left).op s') := by
          rw [← P.obj.presheaf.map_comp_apply, ← P.obj.presheaf.map_comp_apply]
          rfl
        change Q.obj.presheaf.map (i ≫ (homOfLE inf_le_left).op) (φ_app W₁.unop s') =
          (S.presheaf.map (homOfLE inf_le_right).op (u x.1 : Γ(S, U x.1)) *
            trivializationCoordinate P.obj (tP x.1) (homOfLE (inf_le_right.trans inf_le_left))
              (P.obj.presheaf.map (homOfLE inf_le_left).op (P.obj.presheaf.map i s'))) •
            Q.obj.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op
              (trivializationGenerator Q.obj (tQ x.1))
        rw [hP]
        rw [← hcoord] at h1
        exact h1 }⟩
  have hIso : IsIso φ := by
    refine isIso_of_forall_exists_bijective_smul φ fun x ↦
      ⟨U x, hxU x, P.obj.presheaf.map (homOfLE (inf_le_left : U x ≤ VP x)).op
        (trivializationGenerator P.obj (tP x)), fun W i ↦ ?_⟩
    have hφgen : φ.app (U x) (P.obj.presheaf.map (homOfLE (inf_le_left : U x ≤ VP x)).op
          (trivializationGenerator P.obj (tP x))) =
        (u x : Γ(S, U x)) • Q.obj.presheaf.map (homOfLE (inf_le_right : U x ≤ VQ x)).op
          (trivializationGenerator Q.obj (tQ x)) := by
      refine hφ_uniq (U x) _ _ fun y ↦ ?_
      have : Nonempty (U x ⊓ U y : S.Opens) := ⟨⟨y.1, y.2, hxU y.1⟩⟩
      have : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
      have : Nonempty (U y) := ⟨⟨y.1, hxU y.1⟩⟩
      have : Nonempty (VP x) := ⟨⟨x, hxP x⟩⟩
      have : Nonempty (VQ x) := ⟨⟨x, hxQ x⟩⟩
      have : Nonempty (VP y) := ⟨⟨y.1, hxP y.1⟩⟩
      have : Nonempty (VQ y) := ⟨⟨y.1, hxQ y.1⟩⟩
      apply germ_genericPoint_injective_of_isInvertible Q
      have hη := genericPoint_mem_of_nonempty (U x ⊓ U y : S.Opens)
      rw [Q.obj.map_smul, Q.obj.germ_smul, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, Q.obj.germ_smul, map_mul,
        TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply]
      have hsV := eq_trivializationCoordinate_smul_map_trivializationGenerator P.obj (tP y)
        (homOfLE (inf_le_right.trans inf_le_left : U x ⊓ U y ≤ VP y))
        (P.obj.presheaf.map (homOfLE inf_le_left).op
          (P.obj.presheaf.map (homOfLE inf_le_left).op (trivializationGenerator P.obj (tP x))))
      have hgerm := congrArg (P.obj.presheaf.germ (U x ⊓ U y) (genericPoint S) hη) hsV
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, P.obj.germ_smul,
        TopCat.Presheaf.germ_res_apply] at hgerm
      have hΨ := congrArg Ψ hgerm
      rw [hu x, LinearEquiv.map_smul, hu y, smul_smul, mul_comm] at hΨ
      exact hΨ
    have huW : IsUnit (S.presheaf.map i.op (u x : Γ(S, U x))) := (u x).isUnit.map _
    have hfun : (fun r : Γ(S, W) ↦ r • Q.obj.presheaf.map i.op
          (φ.app (U x) (P.obj.presheaf.map (homOfLE inf_le_left).op
            (trivializationGenerator P.obj (tP x))))) =
        fun r ↦ (r * S.presheaf.map i.op (u x : Γ(S, U x))) •
          Q.obj.presheaf.map (i ≫ homOfLE (inf_le_right : U x ≤ VQ x)).op
            (trivializationGenerator Q.obj (tQ x)) := by
      funext r; rw [hφgen, Q.obj.map_smul, smul_smul, ← Q.obj.presheaf.map_comp_apply]; rfl
    rw [hfun]
    refine ⟨fun r₁ r₂ hr ↦ ?_, fun z ↦ ?_⟩
    · have := (existsUnique_eq_smul_map_trivializationGenerator Q.obj (tQ x)
        (i ≫ homOfLE inf_le_right) _).unique rfl hr.symm
      exact huW.mul_left_inj.mp this.symm
    · obtain ⟨q, hq, -⟩ := existsUnique_eq_smul_map_trivializationGenerator Q.obj (tQ x)
        (i ≫ homOfLE inf_le_right) z
      refine ⟨q * ((huW.unit⁻¹ : Γ(S, W)ˣ) : Γ(S, W)), ?_⟩
      dsimp only
      rw [mul_assoc, show ((huW.unit⁻¹ : Γ(S, W)ˣ) : Γ(S, W)) *
          S.presheaf.map i.op (u x : Γ(S, U x)) = 1 from Units.inv_mul huW.unit,
        mul_one, ← hq]
  exact ⟨asIso φ⟩

end NormalLineBundle

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
