module

public import Lib.General.Geometry.PointsOfProperSchemes
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMHopfDualBound
import Lib.Shimura.CongruenceRelation.KernelReduction
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Algebra.Hom

public section
noncomputable section
open AlgebraicGeometry CategoryTheory CommRingCat Limits MonoidalCategory
  CartesianMonoidalCategory NumberField Over TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField
namespace Lib.HilbertModularForms.Geometry.Engine
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma isFiniteKernelRing_baseChange {V B : Type} [CommRing V] [CommRing B] [Algebra V B]
    {A_V : Over (Spec (.of V))} [AddObj A_V] [ModuleObj (𝓞 F) A_V]
    {A_B : Over (Spec (.of B))} [AddObj A_B] [ModuleObj (𝓞 F) A_B]
    {pB : (Over.map (specMap (algebraMap V B))).obj A_B ⟶ A_V}
    (hBC : IsGroupBaseChange (R := 𝓞 F) (specMap (algebraMap V B)) pB)
    {p : ℕ} [Flat (p • 𝟙 A_V).left] {S_V : CommAlgCat V} {ι_V : specOver V S_V ⟶ A_V}
    (hkerV : IsFiniteKernelRing (p • 𝟙 A_V) S_V ι_V) :
    ∃ ι_B : specOver B (CommAlgCat.of B (B ⊗[V] S_V)) ⟶ A_B,
      IsFiniteKernelRing (p • 𝟙 A_B) (CommAlgCat.of B (B ⊗[V] S_V)) ι_B := by
  have := hkerV.isClosedImmersion
  have := hkerV.finite
  have h_push : IsPushout (ofHom (algebraMap V B)) (ofHom (algebraMap V S_V))
      (ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[V] B ⊗[V] S_V).toRingHom)
      (ofHom (Algebra.TensorProduct.includeRight : S_V →ₐ[V] B ⊗[V] S_V).toRingHom) :=
    isPushout_tensorProduct V B S_V
  have h_pb := isPullback_SpecMap_of_isPushout (h := h_push)
  let j_V : (Over.map (specMap (algebraMap V B))).obj
      (specOver B (CommAlgCat.of B (B ⊗[V] S_V))) ⟶ specOver V S_V :=
    Over.homMk (Spec.map (ofHom (Algebra.TensorProduct.includeRight :
      S_V →ₐ[V] B ⊗[V] S_V).toRingHom)) h_pb.w.symm
  let ι_B : specOver B (CommAlgCat.of B (B ⊗[V] S_V)) ⟶ A_B := hBC.pointEquiv.symm (j_V ≫ ι_V)
  have hι_pb : IsPullback ι_B.left j_V.left pB.left ι_V.left := by
    have h_out : IsPullback (ι_B.left ≫ A_B.hom) j_V.left (specMap (algebraMap V B))
        (ι_V.left ≫ A_V.hom) := by
      rw [ι_B.w, ι_V.w]
      exact h_pb
    have hw : ι_B.left ≫ pB.left = j_V.left ≫ ι_V.left := by
      have := congrArg CommaMorphism.left (hBC.pointEquiv.apply_symm_apply (j_V ≫ ι_V))
      simpa [hBC.pointEquiv_apply, ι_B] using this
    exact IsPullback.of_right h_out hw hBC.isPullback.flip
  refine ⟨ι_B, ⟨inferInstance, fun {_} ↦ have := hkerV.flat; inferInstance,
    MorphismProperty.of_isPullback hι_pb.flip hkerV.isClosedImmersion, ?_, ?_⟩⟩
  · have hpιV : p • ι_V = 0 := by simpa [comp_nsmul] using hkerV.comp_eq_zero
    rw [comp_nsmul, Category.comp_id, ← hBC.pointEquiv.injective.eq_iff,
      ← Nat.cast_smul_eq_nsmul (𝓞 F), LinearEquiv.map_smul, map_zero,
      hBC.pointEquiv.apply_symm_apply, ← ModuleObj.comp_smul, Nat.cast_smul_eq_nsmul, hpιV,
      AddMonObj.comp_zero]
  · intro T y hy
    have hyV : hBC.pointEquiv y ≫ (p • 𝟙 A_V) = 0 := by
      rw [comp_nsmul, Category.comp_id, ← Nat.cast_smul_eq_nsmul (𝓞 F), ← LinearEquiv.map_smul,
        Nat.cast_smul_eq_nsmul]
      simpa [comp_nsmul] using congrArg (fun x ↦ hBC.pointEquiv x) hy
    obtain ⟨w, hw⟩ := hkerV.exists_comp_eq (hBC.pointEquiv y) hyV
    refine ⟨Over.homMk (h_pb.lift T.hom w.left w.w.symm) (h_pb.lift_fst T.hom w.left w.w.symm), ?_⟩
    apply hBC.pointEquiv.injective
    rw [hBC.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      ← hBC.pointEquiv_apply, hBC.pointEquiv.apply_symm_apply, ← Category.assoc]
    have hw' : (Over.map (specMap (algebraMap V B))).map
        (Over.homMk (h_pb.lift T.hom w.left w.w.symm) (h_pb.lift_fst T.hom w.left w.w.symm)) ≫
        j_V = w :=
      OverMorphism.ext (h_pb.lift_snd T.hom w.left w.w.symm)
    rw [hw', hw]

lemma finrank_kernel_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ) {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {V : Type} [CommRing V] [ValuativeArc V] {τ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ X.U_ab.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = X.ηU τ)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (χ : V →+* k) :
    ∃ (S : CommAlgCat k) (ι : specOver k S ⟶ X.fiber (specMap χ ≫ y)),
      IsFiniteKernelRing (p • 𝟙 (X.fiber (specMap χ ≫ y))) S ι ∧
      Module.finrank k S = p ^ (2 * Module.finrank ℚ F) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := rmConcreteFamily_isIsogeny_nsmul X y hp0
  obtain ⟨S_V, ι_V, hkerV⟩ := exists_finite_kernel_ring (f := p • 𝟙 (X.fiber y)) inferInstance
  have : Module.Finite V S_V := hkerV.finite
  have : Module.Flat V S_V := hkerV.flat
  have : Module.Free V S_V := Module.free_of_flat_of_isLocalRing
  algebraize [χ]
  obtain ⟨ι_k, hker_k⟩ := isFiniteKernelRing_baseChange
    (rmConcreteFamily_fiberMap_isGroupBaseChange X (rfl : specMap χ ≫ y = specMap χ ≫ y)) hkerV
  have hy' : specMap (algebraMap V ℂ) ≫ y = X.ηU τ := by rw [← ValuativeArc.genericPt_eq, hy]
  obtain ⟨ι_ℂ, hker_ℂ⟩ := isFiniteKernelRing_baseChange
    (rmConcreteFamily_fiberMap_isGroupBaseChange X hy') hkerV
  let S_ℂ := CommAlgCat.of ℂ (ℂ ⊗[V] S_V)
  have := hker_ℂ.isClosedImmersion
  have : Mono ι_ℂ := mono_of_mono_left ι_ℂ
  have : Module.Finite ℂ S_ℂ := hker_ℂ.finite
  let b := Module.Free.chooseBasis V S_V
  have hfin_eq : Module.finrank k (k ⊗[V] S_V) = Module.finrank ℂ S_ℂ := by
    rw [Module.finrank_eq_card_basis (b.baseChange k), Module.finrank_eq_card_basis (b.baseChange ℂ)]
  have hpιℂ : p • ι_ℂ = 0 := by simpa [comp_nsmul] using hker_ℂ.comp_eq_zero
  let e_unit : specOver ℂ ℂ ≅ 𝟙_ (Over (Spec (.of ℂ))) := Over.isoMk (Iso.refl _) (by simp)
  let eqv := Equiv.ofBijective _ (specOver.map_bijective (R := ℂ) (C := S_ℂ) (D := ℂ))
  let toTors : (S_ℂ →ₐ[ℂ] ℂ) →
      {z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ) // p • z = 0} := fun o ↦
    ⟨e_unit.inv ≫ specOver.map o ≫ ι_ℂ, by
      rw [← Nat.cast_smul_eq_nsmul (𝓞 F), ← ModuleObj.comp_smul, ← ModuleObj.comp_smul,
        Nat.cast_smul_eq_nsmul, hpιℂ, AddMonObj.comp_zero, AddMonObj.comp_zero]⟩
  have hbij : Function.Bijective toTors := by
    refine ⟨fun o₁ o₂ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · apply (specOver.map_bijective (R := ℂ)).injective
      rw [← cancel_mono ι_ℂ, ← cancel_epi e_unit.inv]
      exact congrArg Subtype.val h
    · obtain ⟨w, hw⟩ := hker_ℂ.exists_comp_eq (e_unit.hom ≫ z) (by
        rw [comp_nsmul, Category.comp_id, ← Nat.cast_smul_eq_nsmul (𝓞 F), ← ModuleObj.comp_smul,
          Nat.cast_smul_eq_nsmul, hz, AddMonObj.comp_zero])
      refine ⟨eqv.symm w, Subtype.ext ?_⟩
      change e_unit.inv ≫ eqv (eqv.symm w) ≫ ι_ℂ = z
      rw [eqv.apply_symm_apply, hw, e_unit.inv_hom_id_assoc]
  have hdim_F : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
    rw [Module.finrank_pi, NumberField.IsTotallyReal.finrank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hcard : Nat.card (S_ℂ →ₐ[ℂ] ℂ) = p ^ (2 * Module.finrank ℚ F) := by
    rw [Nat.card_congr (Equiv.ofBijective toTors hbij), (X.u τ).card_torsion hp0, hdim_F, mul_comm]
  have : Finite (S_ℂ →ₐ[ℂ] ℂ) := Nat.finite_of_card_ne_zero (hcard.symm ▸ pow_ne_zero _ hp0)
  let : Fintype (S_ℂ →ₐ[ℂ] ℂ) := Fintype.ofFinite _
  have hev_inj : Function.Injective (⟨⟨fun (s : S_ℂ) (o : S_ℂ →ₐ[ℂ] ℂ) ↦ o s,
      fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩ : S_ℂ →ₗ[ℂ] ((S_ℂ →ₐ[ℂ] ℂ) → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro s hs; by_contra hs0
    have hcoset : ∀ {T : Over (Spec (.of ℂ))} (x y z : T ⟶ specOver ℂ S_ℂ),
        ∃ w : T ⟶ specOver ℂ S_ℂ, w ≫ ι_ℂ = x ≫ ι_ℂ - y ≫ ι_ℂ + z ≫ ι_ℂ :=
      fun x y z ↦ hker_ℂ.exists_comp_eq _ (by
        rw [comp_nsmul, Category.comp_id, smul_add, smul_sub, ← comp_nsmul, ← comp_nsmul,
          ← comp_nsmul, hpιℂ, AddMonObj.comp_zero, AddMonObj.comp_zero, AddMonObj.comp_zero,
          sub_self, add_zero])
    obtain ⟨o, ho⟩ := cartier (V := ℂ) ℂ inferInstance hcoset hs0
    exact ho (congrFun hs o)
  have hle1 : Module.finrank ℂ S_ℂ ≤ Fintype.card (S_ℂ →ₐ[ℂ] ℂ) := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hev_inj
  have hli : LinearIndependent ℂ (fun o : S_ℂ →ₐ[ℂ] ℂ ↦ o.toLinearMap) := by
    have h1 := (linearIndependent_monoidHom S_ℂ ℂ).comp (fun o : S_ℂ →ₐ[ℂ] ℂ ↦ o.toMonoidHom)
      (fun o₁ o₂ h ↦ AlgHom.ext fun x ↦ congrArg (fun f : S_ℂ →* ℂ ↦ f x) h)
    rw [Fintype.linearIndependent_iff]
    intro c hc o
    exact linearIndependent_iff'.mp h1 Finset.univ c
      (funext fun s ↦ by simpa using LinearMap.congr_fun hc s) o (Finset.mem_univ o)
  have hle2 : Fintype.card (S_ℂ →ₐ[ℂ] ℂ) ≤ Module.finrank ℂ S_ℂ := by
    simpa [Subspace.dual_finrank_eq] using hli.fintype_card_le_finrank
  exact ⟨CommAlgCat.of k (k ⊗[V] S_V), ι_k, hker_k,
    by rw [hfin_eq, le_antisymm hle1 hle2, ← Nat.card_eq_fintype_card, hcard]⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma exists_hopf_of_kernel {k : Type} [Field k] {A : Over (Spec (.of k))} [AddObj A]
    [ModuleObj (𝓞 F) A] {p : ℕ} {S : CommAlgCat k} {ι : specOver k S ⟶ A}
    (isKer : IsFiniteKernelRing (p • 𝟙 A) S ι) :
    ∃ (H : FiniteCommHopfAlg k S) (α_act : 𝓞 F → (S →ₐ[k] S)),
      (specOver.map H.comul ≫ ι =
        specOver.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S) ≫ ι +
        specOver.map (Algebra.TensorProduct.includeRight : S →ₐ[k] S ⊗[k] S) ≫ ι) ∧
      (specOver.map H.counit ≫ ι = 0) ∧
      (∀ a : 𝓞 F, specOver.map (α_act a) ≫ ι = a • ι) := by
  have := isKer.isClosedImmersion
  have : Mono ι := mono_of_mono_left ι
  have hpι : p • ι = 0 := by simpa [comp_nsmul] using isKer.comp_eq_zero
  have liftKer : ∀ {T : CommAlgCat k} (u : specOver k T ⟶ A), p • u = 0 →
      {f : S →ₐ[k] T // specOver.map f ≫ ι = u} := fun {T} u hu ↦
    let h := isKer.exists_comp_eq u (by simpa [comp_nsmul] using hu)
    let eqv := Equiv.ofBijective _ (specOver.map_bijective (R := k) (C := S) (D := T))
    ⟨eqv.symm h.choose, by change eqv (eqv.symm h.choose) ≫ ι = u; rw [eqv.apply_symm_apply, h.choose_spec]⟩
  let SS : CommAlgCat k := CommAlgCat.of k (S ⊗[k] S)
  let L : S →ₐ[k] S ⊗[k] S := Algebra.TensorProduct.includeLeft
  let R : S →ₐ[k] S ⊗[k] S := Algebra.TensorProduct.includeRight
  let comul := liftKer (T := SS) (specOver.map L ≫ ι + specOver.map R ≫ ι) (by
    simp [smul_add, ← comp_nsmul, hpι])
  let counit := liftKer (T := CommAlgCat.of k k) (0 : specOver k k ⟶ A) (smul_zero _)
  let antipode := liftKer (T := S) (-ι) (by rw [smul_neg, hpι, neg_zero])
  let α_act (a : 𝓞 F) := liftKer (T := S) (a • ι) (by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 F), smul_comm, Nat.cast_smul_eq_nsmul, hpι, smul_zero])
  have ext_ker {T : CommAlgCat k} {f g : S →ₐ[k] T}
      (h : specOver.map f ≫ ι = specOver.map g ≫ ι) : f = g :=
    (specOver.map_bijective (R := k)).injective ((cancel_mono ι).mp h)
  have h_coassoc : (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map comul.1 (AlgHom.id k S)).comp comul.1) =
      (Algebra.TensorProduct.map (AlgHom.id k S) comul.1).comp comul.1 := by
    apply ext_ker (T := CommAlgCat.of k (S ⊗[k] (S ⊗[k] S)))
    rw [← specOver.map_comp_assoc, ← specOver.map_comp_assoc, comul.2, comp_add, comp_add,
      ← specOver.map_comp_assoc, comul.2, comp_add]
    have hL1 : (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
          ((Algebra.TensorProduct.map comul.1 (AlgHom.id k S)).comp L) =
        ((Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
          (Algebra.TensorProduct.includeLeft : S ⊗[k] S →ₐ[k] (S ⊗[k] S) ⊗[k] S)).comp comul.1 := by
      ext; simp [L]
    have hR1 : (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
          ((Algebra.TensorProduct.map comul.1 (AlgHom.id k S)).comp R) =
        (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
          (Algebra.TensorProduct.includeRight : S →ₐ[k] (S ⊗[k] S) ⊗[k] S) := by
      ext; simp [R]
    have hL2 : (Algebra.TensorProduct.map (AlgHom.id k S) comul.1).comp L =
        (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] (S ⊗[k] S)) := by ext; simp [L]
    have hR2 : (Algebra.TensorProduct.map (AlgHom.id k S) comul.1).comp R =
        (Algebra.TensorProduct.includeRight : S ⊗[k] S →ₐ[k] S ⊗[k] (S ⊗[k] S)).comp comul.1 := by
      ext; simp [R]
    simp only [specOver.map_comp_assoc]
    rw [hL1, hR1, hL2, hR2,
      ← specOver.map_comp_assoc, comul.2, comp_add,
      ← specOver.map_comp_assoc (φ := comul.1), comul.2, comp_add]
    simp only [specOver.map_comp_assoc]
    have h1 : ((Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
        (Algebra.TensorProduct.includeLeft : S ⊗[k] S →ₐ[k] (S ⊗[k] S) ⊗[k] S)).comp L =
        Algebra.TensorProduct.includeLeft := by ext; simp [L, Algebra.TensorProduct.one_def]
    have h2 : ((Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
        (Algebra.TensorProduct.includeLeft : S ⊗[k] S →ₐ[k] (S ⊗[k] S) ⊗[k] S)).comp R =
        (Algebra.TensorProduct.includeRight : S ⊗[k] S →ₐ[k] S ⊗[k] (S ⊗[k] S)).comp L := by
      ext; simp [L, R]
    have h3 : (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
        (Algebra.TensorProduct.includeRight : S →ₐ[k] (S ⊗[k] S) ⊗[k] S) =
        (Algebra.TensorProduct.includeRight : S ⊗[k] S →ₐ[k] S ⊗[k] (S ⊗[k] S)).comp R := by
      ext; simp [R, Algebra.TensorProduct.one_def]
    rw [h1, h2, h3, add_assoc]
  have h_cl : (Algebra.TensorProduct.lid k S).toAlgHom.comp
      ((Algebra.TensorProduct.map counit.1 (AlgHom.id k S)).comp comul.1) = AlgHom.id k S := by
    apply ext_ker (T := S)
    rw [← specOver.map_comp_assoc, ← specOver.map_comp_assoc, comul.2, comp_add, comp_add,
      specOver.map_comp_assoc, specOver.map_comp_assoc,
      specOver.map_comp_assoc, specOver.map_comp_assoc]
    have hL1 : ((Algebra.TensorProduct.lid k S).toAlgHom.comp
        (Algebra.TensorProduct.map counit.1 (AlgHom.id k S))).comp L =
        (Algebra.ofId k S).comp counit.1 := by ext; simp [L, Algebra.algebraMap_eq_smul_one]
    have hR1 : ((Algebra.TensorProduct.lid k S).toAlgHom.comp
        (Algebra.TensorProduct.map counit.1 (AlgHom.id k S))).comp R = AlgHom.id k S := by ext; simp [R]
    rw [hL1, hR1, ← specOver.map_comp_assoc, counit.2, AddMonObj.comp_zero, zero_add]
  have h_cr : (Algebra.TensorProduct.rid k k S).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k S) counit.1).comp comul.1) = AlgHom.id k S := by
    apply ext_ker (T := S)
    rw [← specOver.map_comp_assoc, ← specOver.map_comp_assoc, comul.2, comp_add, comp_add,
      specOver.map_comp_assoc, specOver.map_comp_assoc,
      specOver.map_comp_assoc, specOver.map_comp_assoc]
    have hL1 : ((Algebra.TensorProduct.rid k k S).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k S) counit.1)).comp L = AlgHom.id k S := by ext; simp [L]
    have hR1 : ((Algebra.TensorProduct.rid k k S).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k S) counit.1)).comp R =
        (Algebra.ofId k S).comp counit.1 := by ext; simp [R, Algebra.algebraMap_eq_smul_one]
    rw [hL1, hR1, ← specOver.map_comp_assoc, counit.2, AddMonObj.comp_zero, add_zero]
  have h_al : (Algebra.TensorProduct.lmul' k (S := S)).comp
      ((Algebra.TensorProduct.map antipode.1 (AlgHom.id k S)).comp comul.1) =
      (Algebra.ofId k S).comp counit.1 := by
    apply ext_ker (T := S)
    rw [← specOver.map_comp_assoc, ← specOver.map_comp_assoc, comul.2, comp_add, comp_add,
      specOver.map_comp_assoc, specOver.map_comp_assoc,
      specOver.map_comp_assoc, specOver.map_comp_assoc]
    have hL1 : ((Algebra.TensorProduct.lmul' k (S := S)).comp
        (Algebra.TensorProduct.map antipode.1 (AlgHom.id k S))).comp L = antipode.1 := by ext; simp [L]
    have hR1 : ((Algebra.TensorProduct.lmul' k (S := S)).comp
        (Algebra.TensorProduct.map antipode.1 (AlgHom.id k S))).comp R = AlgHom.id k S := by ext; simp [R]
    rw [hL1, hR1, antipode.2, specOver.map_id, Category.id_comp, neg_add_cancel,
      ← specOver.map_comp_assoc, counit.2, AddMonObj.comp_zero]
  have h_cocomm : (Algebra.TensorProduct.comm k S S).toAlgHom.comp comul.1 = comul.1 := by
    apply ext_ker (T := SS)
    rw [← specOver.map_comp_assoc, comul.2, comp_add,
      specOver.map_comp_assoc, specOver.map_comp_assoc]
    have hL1 : (Algebra.TensorProduct.comm k S S).toAlgHom.comp L = R := by ext; simp [L, R]
    have hR1 : (Algebra.TensorProduct.comm k S S).toAlgHom.comp R = L := by ext; simp [L, R]
    rw [hL1, hR1, add_comm]
  exact ⟨⟨comul.1, counit.1, antipode.1, h_coassoc, h_cl, h_cr, h_al, h_cocomm⟩,
    fun a ↦ (α_act a).1, comul.2, counit.2, fun a ↦ (α_act a).2⟩

lemma existsUnique_lift_of_isNilpotent {k : Type} [Field k] {g : ℕ}
    {A : Over (Spec (.of k))} [AddObj A] {V_op : A.left.Opens} {z : Fin g → Γ(A.left, V_op)}
    (hz : IsEtaleChart A.hom V_op z) (h0_in : LandsIn (0 : specOver k k ⟶ A).left V_op) :
    ∀ (N : ℕ) (_ : 1 ≤ N) {R : Type} [CommRing R] [Algebra k R] (ε : R →ₐ[k] k)
      (_ : (RingHom.ker ε.toRingHom) ^ N = ⊥) (l : Fin g → R)
      (_ : ∀ j, ε (l j) = PointFn.ofSection (z j) (.of k) (0 : specOver k k ⟶ A).left),
      ∃! y : specOver k R ⟶ A, specOver.map ε ≫ y = 0 ∧ LandsIn y.left V_op ∧
        (fun s ↦ PointFn.ofSection s (.of R) y.left) ∘ z = l := by
  intro N
  induction N with
  | zero => intro hN; omega
  | succ N ih =>
    intro _ R _ _ ε hNm l hl
    by_cases hN0 : N = 0
    · subst hN0
      have hε_bij : Function.Bijective ε :=
        ⟨(RingHom.injective_iff_ker_eq_bot ε.toRingHom).mpr (by simpa using hNm),
          fun c ↦ ⟨algebraMap k R c, by simp⟩⟩
      let e₀ := AlgEquiv.ofBijective ε hε_bij
      have h0_left : (0 : specOver k R ⟶ A).left =
          Spec.map (ofHom e₀.symm.toRingHom) ≫ (0 : specOver k k ⟶ A).left :=
        congrArg CommaMorphism.left (AddMonObj.comp_zero (specOver.map e₀.symm.toAlgHom)).symm
      refine ⟨0, ⟨AddMonObj.comp_zero _, by rw [h0_left]; exact h0_in.comp _, ?_⟩,
        fun y' ⟨hy', _⟩ ↦ ?_⟩
      · ext j
        rw [Function.comp_apply, h0_left,
          PointFn.isRegularOn_ofSection (z j) (ofHom e₀.symm.toRingHom)
            (t := (0 : specOver k k ⟶ A).left) h0_in]
        apply e₀.injective
        exact (e₀.apply_symm_apply _).trans (hl j).symm
      · calc y' = specOver.map (e₀.symm.toAlgHom.comp e₀.toAlgHom) ≫ y' := by simp
          _ = specOver.map e₀.symm.toAlgHom ≫ (specOver.map ε ≫ y') := by
              rw [← specOver.map_comp_assoc]; rfl
          _ = 0 := by rw [hy', AddMonObj.comp_zero]
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      let I' := (RingHom.ker ε.toRingHom) ^ N
      let R' := R ⧸ I'
      let ψ_alg : R →ₐ[k] R' := Ideal.Quotient.mkₐ k I'
      let ψ : CommRingCat.of R ⟶ CommRingCat.of R' := ofHom ψ_alg.toRingHom
      have hψ : IsSqZeroExt ψ :=
        { coe_surjective := Ideal.Quotient.mk_surjective
          mul_eq_zero := fun {a b} ha hb ↦ by
            have ha' : a ∈ I' := Ideal.Quotient.eq_zero_iff_mem.mp ha
            have hb' : b ∈ I' := Ideal.Quotient.eq_zero_iff_mem.mp hb
            have hle : I' * I' ≤ ⊥ := by
              rw [← hNm, ← pow_add]
              exact Ideal.pow_le_pow_right (by omega)
            exact Ideal.mem_bot.mp (hle (Ideal.mul_mem_mul ha' hb')) }
      let ε' : R' →ₐ[k] k := Ideal.Quotient.liftₐ I' ε fun _ hx ↦ Ideal.pow_le_self hN0 hx
      have hε'_pow : (RingHom.ker ε'.toRingHom) ^ N = ⊥ := by
        have hker_eq : RingHom.ker ε'.toRingHom =
            (RingHom.ker ε.toRingHom).map (Ideal.Quotient.mk I') := by
          ext x; induction x using Quotient.inductionOn with | _ x =>
          refine ⟨fun hx ↦ Ideal.mem_map_of_mem _ hx, fun hx ↦ ?_⟩
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
          rcases hx with ⟨y, hy, hyx⟩
          change ε' (Ideal.Quotient.mk I' x) = 0
          change Ideal.Quotient.mk I' y = Ideal.Quotient.mk I' x at hyx
          rw [← hyx]; exact hy
        rw [hker_eq, ← Ideal.map_pow]; exact Ideal.map_quotient_self I'
      obtain ⟨y', ⟨hy'_0, hy'_in, hy'_z⟩, hy'_uniq⟩ :=
        ih hN1 ε' hε'_pow (Ideal.Quotient.mk I' ∘ l) (fun j ↦ hl j)
      have hε_comp : ε'.comp ψ_alg = ε := by ext x; rfl
      have hy'_over : y'.left ≫ A.hom = Spec.map ψ ≫ (specOver k R).hom :=
        y'.w.trans (by simp [specOver, ψ, ψ_alg, ← Spec.map_comp, ← ofHom_comp])
      obtain ⟨y, ⟨hy_red, hy_z⟩, hy_uniq⟩ :=
        hz y'.left l hy'_in hy'_over (by rw [hy'_z]; ext j; rfl)
      refine ⟨y, ⟨?_, hψ.landsIn_of_comp (by rw [hy_red]; exact hy'_in), hy_z⟩, ?_⟩
      · rw [← hε_comp, ← specOver.map_comp_assoc]
        exact (congrArg (specOver.map ε' ≫ ·) (OverMorphism.ext hy_red)).trans hy'_0
      · intro y₂ ⟨hy₂_0, hy₂_in, hy₂_z⟩
        have hy₂_red : specOver.map ψ_alg ≫ y₂ = y' := hy'_uniq _ ⟨by
          rw [← Category.assoc, specOver.map_comp, hε_comp, hy₂_0], hy₂_in.comp _, by
          ext j
          have := PointFn.isRegularOn_ofSection (z j) ψ (t := y₂.left) hy₂_in
          have hmk : (Ideal.Quotient.mkₐ k I') (PointFn.ofSection (z j) (CommRingCat.of R) y₂.left) =
              Ideal.Quotient.mk I' (PointFn.ofSection (z j) (CommRingCat.of R) y₂.left) := rfl
          simpa [specOver.map, ψ, ψ_alg, hmk, ← congrFun hy₂_z j] using this⟩
        exact hy_uniq y₂ ⟨congrArg CommaMorphism.left hy₂_red, hy₂_z⟩


end Lib.HilbertModularForms.Geometry.Engine
