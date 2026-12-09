module

public import Lib.BrumerStark.RitterWeiss.RichDataRayClass
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Snake Lemma for the Top Row of `RichDiagram`

Auxiliary results for `RichData`: elementwise helpers for morphisms of `Rep ℤ G`, finiteness
transfer along exact sequences, and the snake-lemma step `richTopSnake` producing the exact
sequence `U_{H,S,T} → Vθ → Wθ → Cl_S^T(H) → 0` together with the connecting map formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

section Helpers

open scoped AdeleGaloisAction

variable {F H}

lemma rep_sq_apply {G : Type} [Group G] {A B C D : Rep ℤ G} {f₁ : A ⟶ B} {g₁ : B ⟶ D}
    {f₂ : A ⟶ C} {g₂ : C ⟶ D} (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (x : A.V) :
    g₁.hom (f₁.hom x) = g₂.hom (f₂.hom x) := congrArg (·.hom x) heq

lemma rep_comp_zero {G : Type} [Group G] {A B C : Rep ℤ G} {f : A ⟶ B} {g : B ⟶ C}
    (heq : f ≫ g = 0) (x : A.V) : g.hom (f.hom x) = 0 := congrArg (·.hom x) heq

lemma richData_rep_ker_mem {G : Type} [Group G] {A B : Rep ℤ G} (f : A ⟶ B) {a : A.V}
    (ha : f.hom a = 0) : ∃ k : (kernel f).V, (kernel.ι f).hom k = a :=
  ((Rep.exact_iff_function_exact _).1 (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f)) a).1 ha

lemma shortExact_cokernel_comp {G : Type} [Group G] {V K B Cl Y : Rep ℤ G}
    (p : V ⟶ K) (i : K ⟶ B) (q : K ⟶ Cl) (r : B ⟶ Y) (hpq : p ≫ q = 0) (hir : i ≫ r = 0)
    (hK : (ShortComplex.mk p q hpq).Exact) (hq : Epi q) (hB : (ShortComplex.mk i r hir).Exact)
    (hi : Mono i) (hr : Epi r) :
    let clToN := hK.desc (i ≫ cokernel.π (p ≫ i)) (by rw [← Category.assoc, cokernel.condition])
    let nToY := cokernel.desc (p ≫ i) r (by rw [Category.assoc, hir, comp_zero])
    ∃ z : clToN ≫ nToY = 0, (ShortComplex.mk clToN nToY z).ShortExact := by
  intro clToN nToY
  have hz : clToN ≫ nToY = 0 := by
    rw [← cancel_epi q, ← Category.assoc, hK.g_desc, Category.assoc, cokernel.π_desc, hir, comp_zero]
  have hq_comp : q ≫ clToN = i ≫ cokernel.π (p ≫ i) := hK.g_desc _ _
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ ?_ (epi_of_epi_fac (cokernel.π_desc (p ≫ i) r _))⟩
  · rw [Rep.exact_iff_function_exact]; intro y'
    refine ⟨fun hy' ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ congrArg (·.hom c) hz⟩
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective (cokernel.π (p ≫ i))).1 inferInstance y'
    have hπ : nToY.hom ((cokernel.π (p ≫ i)).hom b) = r.hom b :=
      congrArg (·.hom b) (cokernel.π_desc (p ≫ i) r (by rw [Category.assoc, hir, comp_zero]))
    obtain ⟨k, hk⟩ := ((Rep.exact_iff_function_exact _).1 hB b).1 (by rw [← hπ, hb, hy'])
    dsimp only at hk ⊢; exact ⟨q.hom k, by rw [rep_sq_apply hq_comp k, hk, hb]⟩
  · refine (Rep.mono_iff_injective clToN).2 fun c₁ c₂ hc ↦ ?_; dsimp only at *
    rw [← sub_eq_zero, ← map_sub] at hc; rw [← sub_eq_zero]
    obtain ⟨k, hk⟩ := (Rep.epi_iff_surjective q).1 hq (c₁ - c₂); rw [← hk] at hc ⊢
    have hCok := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (p ≫ i) (cokernel.π (p ≫ i)) (cokernel.condition _)) (cokernelIsCokernel (p ≫ i))
    obtain ⟨v, hv⟩ := ((Rep.exact_iff_function_exact _).1 hCok _).1
      (show (cokernel.π (p ≫ i)).hom (i.hom k) = 0 by rw [← rep_sq_apply hq_comp k, hc])
    rw [← (Rep.mono_iff_injective i).1 hi hv]; exact rep_comp_zero hpq v

private lemma module_int_smul_eq {V : Type*} [AddCommGroup V] (m : Module ℤ V) (n : ℤ) (x : V) :
    @HSMul.hSMul ℤ V V (@instHSMul ℤ V
      (@DistribMulAction.toDistribSMul ℤ V _ _ (@Module.toDistribMulAction ℤ V _ _ m)).toSMul)
      n x = ZSMul.zsmul n x := by
  have : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _; subst this; simp only [← zsmul_eq_smul]

lemma rep_finite_of_fg {G : Type} [Group G] (B : Rep ℤ G) [h : AddGroup.FG B.V] :
    Module.Finite ℤ B.V := by
  convert (@Module.Finite.iff_addGroup_fg B.V _).mpr h; exact Subsingleton.elim _ _

lemma addGroup_fg_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) [AddGroup.FG B] : AddGroup.FG A :=
  have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr ‹_›
  Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective f.toIntLinearMap hf)

lemma moduleFinite_middle_of_exact {G : Type} [Group G] {A B C : Rep ℤ G}
    (f : A ⟶ B) (g : B ⟶ C) (z : f ≫ g = 0) (hex : (ShortComplex.mk f g z).Exact)
    [Module.Finite ℤ A.V] [Module.Finite ℤ C.V] : Module.Finite ℤ B.V := by
  have hker : (⊤ : Submodule ℤ B.V) ⊓ LinearMap.ker g.hom.toLinearMap =
      (⊤ : Submodule ℤ A.V).map f.hom.toLinearMap := by
    ext x; have h1 := (Rep.exact_iff_function_exact _).1 hex x
    exact ⟨fun ⟨_, hx⟩ ↦ let ⟨y, hy⟩ := h1.mp hx; ⟨y, trivial, hy⟩,
      fun ⟨y, _, hy⟩ ↦ ⟨trivial, h1.mpr ⟨y, hy⟩⟩⟩
  exact ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g.hom.toLinearMap (IsNoetherian.noetherian _)
    (by rw [hker]; exact (Module.Finite.fg_top (R := ℤ)).map f.hom.toLinearMap)⟩

lemma richTopSnake (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {V W : Rep ℤ (GalG F H)} (jToV : smoothIdelesRepAux F H S T ⟶ V) (vToW : V ⟶ W)
    (hjvw : jToV ≫ vToW = 0) (hSE_VW : (ShortComplex.mk jToV vToW hjvw).ShortExact)
    (θ : V ⟶ globalSplittingModule F H) (θW : W ⟶ augIdeal F H)
    (hcommJ : jToV ≫ θ = smoothIdelesToIdeleClassAux F H S T ≫
      Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
    (hcommW : vToW ≫ θW = θ ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H))
    (hepiθ : Epi θ)
    (hzU : smoothSUnitsToSmoothIdelesAux F H S T ≫ smoothIdelesToIdeleClassAux F H S T = 0)
    (hExU : (ShortComplex.mk (smoothSUnitsToSmoothIdelesAux F H S T)
      (smoothIdelesToIdeleClassAux F H S T) hzU).Exact)
    (hzCl : smoothIdelesToIdeleClassAux F H S T ≫ ideleClassToRayClassS F H S T = 0)
    (hEpiCl : Epi (ideleClassToRayClassS F H S T))
    (hExCl : (ShortComplex.mk (smoothIdelesToIdeleClassAux F H S T)
      (ideleClassToRayClassS F H S T) hzCl).Exact) :
    let uToVθ : smoothSUnitsRep F H S T ⟶ kernel θ :=
      kernel.lift θ (smoothSUnitsToSmoothIdelesAux F H S T ≫ jToV)
        (by rw [Category.assoc, hcommJ, reassoc_of% hzU, zero_comp])
    let vθToWθ : kernel θ ⟶ kernel θW :=
      kernel.lift θW (kernel.ι θ ≫ vToW)
        (by rw [Category.assoc, hcommW, kernel.condition_assoc, zero_comp])
    ∃ (huv : uToVθ ≫ vθToWθ = 0) (δ : kernel θW ⟶ Rep.of (rayClassSRep F H S T))
      (hvδ : vθToWθ ≫ δ = 0),
      (ShortComplex.mk uToVθ vθToWθ huv).Exact ∧
      (ShortComplex.mk vθToWθ δ hvδ).Exact ∧
      Epi δ ∧
      ∀ (w : (kernel θW).V) (v : V.V) (c : (ideleClassRep F H).V),
        vToW.hom v = (kernel.ι θW).hom w →
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c = θ.hom v →
        δ.hom w = (ideleClassToRayClassS F H S T).hom c := by
  intro uToVθ vθToWθ
  let incl := Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  let proj := Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  have hSpl : (ShortComplex.mk incl proj
      (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)).ShortExact := by
    simpa [Rep.splittingModuleSES_def] using
      Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
  have huv : uToVθ ≫ vθToWθ = 0 := by
    rw [← cancel_mono (kernel.ι θW), Category.assoc, kernel.lift_ι, ← Category.assoc,
      kernel.lift_ι, Category.assoc, hjvw, comp_zero, zero_comp]
  have hEx_VW := (Rep.exact_iff_function_exact _).1 hSE_VW.exact
  have hEx_Spl := (Rep.exact_iff_function_exact _).1 hSpl.exact
  have hInj_incl := (Rep.mono_iff_injective incl).1 hSpl.mono_f
  have hSurj_vToW := (Rep.epi_iff_surjective vToW).1 hSE_VW.epi_g
  have hδ_lift (w : (kernel θW).V) : ∃ (v : V.V) (c : (ideleClassRep F H).V),
      vToW.hom v = (kernel.ι θW).hom w ∧ incl.hom c = θ.hom v := by
    obtain ⟨v, hv⟩ := hSurj_vToW ((kernel.ι θW).hom w)
    obtain ⟨c, hc⟩ := (hEx_Spl _).1 (show proj.hom (θ.hom v) = 0 by
      change ((ideleClassRep F H).splittingModuleProj (globalFundamentalClass F H)).hom (θ.hom v) = 0
      rw [← rep_sq_apply hcommW v, hv]; exact rep_comp_zero (kernel.condition θW) w)
    exact ⟨v, c, hv, hc⟩
  have hδ_uniq {v₁ v₂ : V.V} {c₁ c₂ : (ideleClassRep F H).V}
      (hv : vToW.hom v₁ = vToW.hom v₂) (hc₁ : incl.hom c₁ = θ.hom v₁) (hc₂ : incl.hom c₂ = θ.hom v₂) :
      (ideleClassToRayClassS F H S T).hom c₁ = (ideleClassToRayClassS F H S T).hom c₂ := by
    obtain ⟨j, hj⟩ := (hEx_VW (v₁ - v₂)).1 (by rw [map_sub, hv, sub_self])
    have hc : c₁ - c₂ = (smoothIdelesToIdeleClassAux F H S T).hom j :=
      hInj_incl (by rw [map_sub, hc₁, hc₂, ← map_sub, ← hj]; exact rep_sq_apply hcommJ j)
    rw [← sub_eq_zero, ← map_sub, hc]; exact rep_comp_zero hzCl j
  let δfun (w : (kernel θW).V) : (Rep.of (rayClassSRep F H S T)).V :=
    (ideleClassToRayClassS F H S T).hom (hδ_lift w).choose_spec.choose
  have hδ_spec (w : (kernel θW).V) {v : V.V} {c : (ideleClassRep F H).V}
      (hv : vToW.hom v = (kernel.ι θW).hom w) (hc : incl.hom c = θ.hom v) :
      δfun w = (ideleClassToRayClassS F H S T).hom c :=
    hδ_uniq ((hδ_lift w).choose_spec.choose_spec.1.trans hv.symm)
      (hδ_lift w).choose_spec.choose_spec.2 hc
  let δadd : (kernel θW).V →+ (Rep.of (rayClassSRep F H S T)).V :=
    AddMonoidHom.mk' δfun fun w₁ w₂ ↦ by
      obtain ⟨v₁, c₁, hv₁, hc₁⟩ := hδ_lift w₁; obtain ⟨v₂, c₂, hv₂, hc₂⟩ := hδ_lift w₂
      rw [hδ_spec (w₁ + w₂) (v := v₁ + v₂) (c := c₁ + c₂) (by rw [map_add, hv₁, hv₂, map_add])
        (by rw [map_add, hc₁, hc₂, map_add]), map_add, hδ_spec w₁ hv₁ hc₁, hδ_spec w₂ hv₂ hc₂]
  let δ : kernel θW ⟶ Rep.of (rayClassSRep F H S T) :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      { toFun := δfun, map_add' := δadd.map_add, map_smul' := fun n w ↦ by
          rw [RingHom.id_apply, module_int_smul_eq (kernel θW).hV2, ← zsmul_eq_smul]; exact δadd.map_zsmul n w }
      fun σ w ↦ by
        obtain ⟨v, c, hv, hc⟩ := hδ_lift w
        change δfun ((kernel θW).ρ σ w) = (Rep.of (rayClassSRep F H S T)).ρ σ (δfun w)
        rw [hδ_spec ((kernel θW).ρ σ w) (v := V.ρ σ v) (c := (ideleClassRep F H).ρ σ c)
          (by rw [Rep.hom_comm_apply vToW σ v, hv, ← Rep.hom_comm_apply (kernel.ι θW) σ w])
          (by rw [Rep.hom_comm_apply incl σ c, hc, ← Rep.hom_comm_apply θ σ v]),
          hδ_spec w hv hc, Rep.hom_comm_apply (ideleClassToRayClassS F H S T) σ c]
  have hvδ : vθToWθ ≫ δ = 0 := Rep.hom_ext <| DFunLike.ext _ _ fun k ↦ by
    change δfun (vθToWθ.hom k) = 0
    rw [hδ_spec (vθToWθ.hom k) (v := (kernel.ι θ).hom k) (c := 0)
      (rep_sq_apply (kernel.lift_ι θW (kernel.ι θ ≫ vToW) _).symm k)
      (by rw [map_zero]; exact (rep_comp_zero (kernel.condition θ) k).symm), map_zero]
  have hEx_uV : (ShortComplex.mk uToVθ vθToWθ huv).Exact := by
    rw [Rep.exact_iff_function_exact]; intro k; refine ⟨fun hk ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ rep_comp_zero huv u⟩
    obtain ⟨j, hj⟩ := (hEx_VW _).1 (show vToW.hom ((kernel.ι θ).hom k) = 0 by
      rw [← rep_sq_apply (kernel.lift_ι θW (kernel.ι θ ≫ vToW) (by rw [Category.assoc, hcommW, kernel.condition_assoc, zero_comp])) k, hk, map_zero])
    obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).1 hExU j).1
      (hInj_incl (by rw [← rep_sq_apply hcommJ j, hj, map_zero]; exact rep_comp_zero (kernel.condition θ) k))
    exact ⟨u, (Rep.mono_iff_injective (kernel.ι θ)).1 inferInstance (by
      dsimp only; rw [rep_sq_apply (kernel.lift_ι θ (smoothSUnitsToSmoothIdelesAux F H S T ≫ jToV) _) u, hu, hj])⟩
  have hEx_Vδ : (ShortComplex.mk vθToWθ δ hvδ).Exact := by
    rw [Rep.exact_iff_function_exact]; intro w; refine ⟨fun hw ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ rep_comp_zero hvδ k⟩
    obtain ⟨v, c, hv, hc⟩ := hδ_lift w
    obtain ⟨j, hj⟩ := ((Rep.exact_iff_function_exact _).1 hExCl c).1 ((hδ_spec w hv hc).symm.trans hw)
    obtain ⟨k, hk⟩ := richData_rep_ker_mem θ (show θ.hom (v - jToV.hom j) = 0 by rw [map_sub, rep_sq_apply hcommJ j, hj, hc, sub_self])
    exact ⟨k, (Rep.mono_iff_injective (kernel.ι θW)).1 inferInstance (by
      rw [rep_sq_apply (kernel.lift_ι θW (kernel.ι θ ≫ vToW) _) k, hk, map_sub,
        rep_comp_zero hjvw j, sub_zero, hv])⟩
  have hEpi_δ : Epi δ := (Rep.epi_iff_surjective _).2 fun r ↦ by
    obtain ⟨c, hc⟩ := (Rep.epi_iff_surjective (ideleClassToRayClassS F H S T)).1 hEpiCl r
    obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective θ).1 hepiθ (incl.hom c)
    obtain ⟨w, hw⟩ := richData_rep_ker_mem θW (show θW.hom (vToW.hom v) = 0 by
      rw [rep_sq_apply hcommW v, hv]; exact rep_comp_zero (Rep.splittingModuleIncl_comp_splittingModuleProj _ _) c)
    exact ⟨w, by change δfun w = r; rw [hδ_spec w hw.symm hv.symm, hc]⟩
  exact ⟨huv, δ, hvδ, hEx_uV, hEx_Vδ, hEpi_δ, fun w v c hv hc ↦ hδ_spec w hv hc⟩

end Helpers

end Lib.BrumerStark.RitterWeiss
