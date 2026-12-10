module

public import Lib.HilbertModularForms.Petersson.InnerProduct
import Lib.HilbertModularForms.Petersson.Integrability
import Lib.HilbertModularForms.Petersson.Measure
import Mathlib.Tactic.TypeStar

/-!
# Right-translation invariance and level-change scaling of the Petersson pairing

Re-exports `Petersson.InnerProduct` and establishes right-translation invariance
(`peterssonInnerLevel_rightTranslate`) and finite-index level-change scaling
(`peterssonInnerLevel_le_subgroup`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem isOpen_conj (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsOpen ((U.map (MulAut.conj h).toMonoidHom : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
      Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
  have heq : (U.map (MulAut.conj h).toMonoidHom : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) =
      (fun x ↦ h⁻¹ * x * h) ⁻¹' (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ by simpa [← hux, mul_assoc] using hu,
      fun hx ↦ ⟨h⁻¹ * x * h, hx, by group⟩⟩
  rw [heq]
  exact hopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)

omit [NumberField.IsTotallyReal F] in
private theorem isCompact_conj (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsCompact ((U.map (MulAut.conj h).toMonoidHom : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
      Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
  rw [Subgroup.coe_map]
  exact hcpt.image ((continuous_const.mul continuous_id).mul continuous_const)

private theorem rightTranslate_mem_CuspForms {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {f : AdelicFn F} (hf : f ∈ CuspForms k U) :
    rightTranslate h₀ f ∈ CuspForms k (U.map (MulAut.conj h₀).toMonoidHom) := by
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun u' hu' z g ↦ ?_⟩,
    fun g ↦ hf.1.1.2 (g * h₀)⟩, fun g ↦ hf.1.2 (g * h₀)⟩, fun g ↦ hf.2 (g * h₀)⟩
  · simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * h₀)
  · obtain ⟨u, hu, rfl⟩ := hu'
    simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    rw [show g * (h₀ * u * h₀⁻¹) * h₀ = (g * h₀) * u by group]
    exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z (g * h₀)

private theorem quotMeasureAt_conj_mul_inv (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (g h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    quotMeasureAt (U.map (MulAut.conj h₀).toMonoidHom) (g * h₀⁻¹) = quotMeasureAt U g := by
  have hG : GammaAt (U.map (MulAut.conj h₀).toMonoidHom) (g * h₀⁻¹) = GammaAt U g := by
    ext γ
    simp only [GammaAt, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine and_congr_right fun _ ↦ ⟨fun ⟨u', ⟨u, hu, h1⟩, h2⟩ ↦ ⟨u, hu, by
      rw [← h2, ← h1]; group⟩, fun ⟨u, hu, h⟩ ↦ ⟨h₀ * u * h₀⁻¹, ⟨u, hu, rfl⟩, by
      rw [← h]; group⟩⟩
  have hP : PGammaAt (U.map (MulAut.conj h₀).toMonoidHom) (g * h₀⁻¹) = PGammaAt U g :=
    congrArg (Subgroup.map pgl2Mk) hG
  simp only [quotMeasureAt]
  rw [hP]

theorem peterssonInnerLevel_rightTranslate {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {f g : AdelicFn F}
    (hf : f ∈ CuspForms k U) (hg : g ∈ CuspForms k U) :
    peterssonInnerLevel k (U.map (MulAut.conj h₀).toMonoidHom)
        (rightTranslate h₀ f) (rightTranslate h₀ g) =
      peterssonInnerLevel k U f g := by
  let U' := U.map (MulAut.conj h₀).toMonoidHom
  have hopen' := isOpen_conj U hopen h₀
  have hcpt' := isCompact_conj U hcpt h₀
  have hf' := rightTranslate_mem_CuspForms h₀ hf
  have hg' := rightTranslate_mem_CuspForms h₀ hg
  let e : DoubleCosetSpace (F := F) U ≃ DoubleCosetSpace (F := F) U' :=
    { toFun := Quotient.map' (· * h₀⁻¹) fun g₁ g₂ ⟨γ, hγ, u, hu, h⟩ ↦
        ⟨γ, hγ, h₀ * u * h₀⁻¹, ⟨u, hu, rfl⟩, by rw [h]; group⟩
      invFun := Quotient.map' (· * h₀) fun g₁ g₂ ⟨γ, hγ, u', ⟨u, hu, h1⟩, h⟩ ↦
        ⟨γ, hγ, u, hu, by
          have h1' : h₀ * u * h₀⁻¹ = u' := h1
          have := congrArg (· * h₀) h
          simpa [← h1', mul_assoc] using this⟩
      left_inv := Quotient.ind fun x ↦ Quotient.sound ⟨1, one_mem _, 1, one_mem _, by simp⟩
      right_inv := Quotient.ind fun x ↦ Quotient.sound ⟨1, one_mem _, 1, one_mem _, by simp⟩ }
  have := finite_doubleCosetSpace_of_isOpen hopen
  let _ := Fintype.ofFinite (DoubleCosetSpace (F := F) U)
  let _ := Fintype.ofEquiv _ e
  simp only [peterssonInnerLevel, rawAdelicIntegral, finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hrel : (doubleCosetSetoid (F := F) U').r (d.out * h₀⁻¹) (e d).out := by
    refine Quotient.exact ?_
    rw [Quotient.out_eq]
    conv_rhs => rw [← Quotient.out_eq d]
    rfl
  rw [integral_quotMeasureAt_congr_doubleCoset hopen' hcpt'
    (fun h ↦ (continuous_peterssonIntegrand hf'.1 hg'.1 h).measurable)
    (fun γ hγ u hu z h ↦ peterssonIntegrand_smul_eq hf'.1 hg'.1 hγ hu z h) hrel,
    quotMeasureAt_conj_mul_inv]
  congr 1; ext z
  simp [peterssonIntegrand, rightTranslate]

omit [NumberField.IsTotallyReal F] in
private theorem finite_quotient_of_le {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) : Finite (U₂ ⧸ U₁.subgroupOf U₂) := by
  classical
  obtain ⟨S, hS⟩ := hcpt₂.elim_finite_subcover (fun u ↦ (u * ·) '' (U₁ : Set _))
    (fun u ↦ (Homeomorph.mulLeft u).isOpenMap _ hopen₁) fun u _ ↦ Set.mem_iUnion.mpr ⟨u, 1, one_mem _, mul_one u⟩
  refine Finite.of_surjective (f := fun u : S.filter (· ∈ U₂) ↦
    QuotientGroup.mk (⟨u.1, (Finset.mem_filter.mp u.2).2⟩ : U₂)) fun q ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨u₀, hu₀S, k, hk₁, hu₀k⟩ := Set.mem_iUnion₂.mp (hS u.2)
  refine ⟨⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, by
    rw [show u₀ = u.1 * k⁻¹ from by rw [← hu₀k]; group]; exact mul_mem u.2 (inv_mem (hle hk₁))⟩⟩,
    QuotientGroup.eq.mpr ?_⟩
  change (u₀⁻¹ * u.1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) ∈ U₁; rw [← hu₀k]; simpa [inv_mul_cancel_left] using hk₁

omit [NumberField.IsTotallyReal F] in
private theorem GammaAt_mul_right {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ U) :
    GammaAt U (g * u) = GammaAt U g := by
  ext γ; simp only [GammaAt, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨v, hv, h⟩ ↦ ⟨u * v * u⁻¹, mul_mem (mul_mem hu hv) (inv_mem hu), by rw [← h]; group⟩,
     fun ⟨v, hv, h⟩ ↦ ⟨u⁻¹ * v * u, mul_mem (mul_mem (inv_mem hu) hv) hu, by rw [← h]; group⟩⟩

omit [NumberField.IsTotallyReal F] in
private theorem mem_GL2Plus_of_mem_center {γ : GL (Fin 2) F}
    (hγ : γ ∈ Subgroup.center (GL (Fin 2) F)) : γ ∈ GL2Plus F := by
  obtain ⟨a, rfl⟩ := mem_center_GL2_isScalar hγ
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]; intro w hw
  rw [show ((Matrix.GeneralLinearGroup.scalar (Fin 2) a).det : F) = (a : F) ^ 2 by simp [sq], map_pow]
  exact sq_pos_of_ne_zero
    ((map_ne_zero_iff _ (InfinitePlace.embedding_of_isReal hw).injective).mpr a.ne_zero)

omit [NumberField.IsTotallyReal F] in
private theorem diagEmb_mem_center_comm {γ : GL (Fin 2) F}
    (hγ : γ ∈ Subgroup.center (GL (Fin 2) F)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    g * diagEmb γ * g⁻¹ = diagEmb γ := by
  obtain ⟨a, rfl⟩ := mem_center_GL2_isScalar hγ
  rw [show g * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * g by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, Matrix.mul_apply, Fin.sum_univ_two, mul_comm], mul_inv_cancel_right]

omit [NumberField.IsTotallyReal F] in
private theorem GammaAt_inf_center (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : GammaAt U g ⊓ Subgroup.center (GL (Fin 2) F) = centerIn U := by
  ext γ; simp only [GammaAt, centerIn, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨⟨_, v, hv, hvg⟩, hzc⟩ ↦ ⟨hzc, ?_⟩, fun ⟨hzc, hu⟩ ↦ ⟨⟨mem_GL2Plus_of_mem_center hzc,
    diagEmb γ, hu, diagEmb_mem_center_comm hzc g⟩, hzc⟩⟩
  have hcomm := diagEmb_mem_center_comm hzc g⁻¹; rw [inv_inv] at hcomm; rw [← hcomm, ← hvg]; simpa [mul_assoc] using hv

private theorem index_eq_relIndex_mul_index_map {G P : Type*} [Group G] [Group P]
    (ψ : G →* P) (hψ : Function.Surjective ψ) (H : Subgroup G)
    (hK_central : ∀ k ∈ ψ.ker, ∀ x : G, x * k = k * x) :
    H.index = (H.subgroupOf ψ.ker).index * (H.map ψ).index := by
  let ιK : ψ.ker →* (H ⊔ ψ.ker : Subgroup G) :=
    { toFun := fun k ↦ ⟨k.1, Subgroup.mem_sup_right k.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let qMap : ψ.ker ⧸ H.subgroupOf ψ.ker →
      (H ⊔ ψ.ker : Subgroup G) ⧸ H.subgroupOf (H ⊔ ψ.ker : Subgroup G) :=
    Quotient.map' ιK fun k₁ k₂ hk ↦ (QuotientGroup.leftRel_apply (s := H.subgroupOf _)).mpr
      ((QuotientGroup.leftRel_apply (s := H.subgroupOf ψ.ker)).mp hk)
  let L : Subgroup G :=
    { carrier := {y : G | ∃ h ∈ H, ∃ k ∈ ψ.ker, h * k = y}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
      mul_mem' := fun ⟨h₁, hh₁, k₁, hk₁, e₁⟩ ⟨h₂, hh₂, k₂, hk₂, e₂⟩ ↦
        ⟨h₁ * h₂, mul_mem hh₁ hh₂, k₁ * k₂, mul_mem hk₁ hk₂, by
          rw [← e₁, ← e₂, mul_assoc h₁ k₁, ← mul_assoc k₁ h₂, ← hK_central k₁ hk₁ h₂]; group⟩
      inv_mem' := fun ⟨h, hh, k, hk, e⟩ ↦ ⟨h⁻¹, inv_mem hh, k⁻¹, inv_mem hk, by
        rw [← e, mul_inv_rev, hK_central k⁻¹ (inv_mem hk) h⁻¹]⟩ }
  have hHL : H ⊔ ψ.ker ≤ L :=
    sup_le (fun h hh ↦ ⟨h, hh, 1, one_mem _, mul_one h⟩) (fun k hk ↦ ⟨1, one_mem _, k, hk, one_mul k⟩)
  have hbij : Function.Bijective qMap := ⟨Quotient.ind₂ fun k₁ k₂ hq ↦ by
      change QuotientGroup.mk (ιK k₁) = QuotientGroup.mk (ιK k₂) at hq
      exact (QuotientGroup.eq (a := k₁) (b := k₂)).mpr ((QuotientGroup.eq (a := ιK k₁) (b := ιK k₂)).mp hq),
    Quotient.ind fun x ↦ by
      obtain ⟨h, hh, k, hk, hhk⟩ := hHL x.2
      refine ⟨QuotientGroup.mk ⟨k, hk⟩, QuotientGroup.eq.mpr ?_⟩
      change (ιK ⟨k, hk⟩).1⁻¹ * x.1 ∈ H; rw [← hhk, hK_central k hk h]; simpa [ιK, inv_mul_cancel_left] using hh⟩
  rw [← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ ψ.ker),
    show H.relIndex (H ⊔ ψ.ker) = (H.subgroupOf ψ.ker).index by
      simp only [Subgroup.relIndex, Subgroup.index_eq_card]; exact (Nat.card_congr (Equiv.ofBijective qMap hbij)).symm,
    ← Subgroup.comap_map_eq, Subgroup.index_comap_of_surjective _ hψ]

omit [NumberField.IsTotallyReal F] in
private theorem relIndex_GammaAt_eq {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    (GammaAt U₁ g).relIndex (GammaAt U₂ g) =
      (centerIn U₁).relIndex (centerIn U₂) * (PGammaAt U₁ g).relIndex (PGammaAt U₂ g) := by
  let G := GammaAt U₂ g; let H := GammaAt U₁ g
  have hHG : H ≤ G := inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono hle))
  have hZ₂G : centerIn U₂ ≤ G := (GammaAt_inf_center U₂ g).symm.trans_le inf_le_left
  let H' : Subgroup G := H.subgroupOf G
  let ψ : G →* PGammaAt U₂ g :=
    { toFun := fun γ ↦ ⟨pgl2Mk γ.1, ⟨γ.1, γ.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one pgl2Mk), map_mul' := fun x y ↦ Subtype.ext (map_mul pgl2Mk x.1 y.1) }
  have hψ_surj : Function.Surjective ψ := fun ⟨_, γ, hγ, hq⟩ ↦ ⟨⟨γ, hγ⟩, Subtype.ext hq⟩
  have hψ_ker : ψ.ker = (centerIn U₂).subgroupOf G := by
    ext γ; simp only [MonoidHom.mem_ker, Subtype.ext_iff, ψ, OneMemClass.coe_one, MonoidHom.coe_mk,
      OneHom.coe_mk, pgl2Mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change γ.1 ∈ Subgroup.center (GL (Fin 2) F) ↔ γ.1 ∈ centerIn U₂
    exact ⟨fun hc ↦ by rw [← GammaAt_inf_center U₂ g]; exact ⟨γ.2, hc⟩, fun hz ↦ hz.1⟩
  have hψ_map : H'.map ψ = (PGammaAt U₁ g).subgroupOf (PGammaAt U₂ g) := by
    ext ⟨q, hq⟩; change (∃ x ∈ H', ψ x = ⟨q, hq⟩) ↔ q ∈ PGammaAt U₁ g
    exact ⟨fun ⟨⟨γ, _⟩, hγH, hq'⟩ ↦ ⟨γ, hγH, congrArg Subtype.val hq'⟩,
      fun ⟨γ, hγH, hq'⟩ ↦ ⟨⟨γ, hHG hγH⟩, hγH, Subtype.ext hq'⟩⟩
  let eK : ψ.ker ≃* centerIn U₂ :=
    { toFun := fun k ↦ ⟨k.1.1, (Subgroup.ext_iff.mp hψ_ker k.1).mp k.2⟩
      invFun := fun z ↦ ⟨⟨z.1, hZ₂G z.2⟩, (Subgroup.ext_iff.mp hψ_ker ⟨z.1, hZ₂G z.2⟩).mpr z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hZ_idx : (H'.subgroupOf ψ.ker).index = (centerIn U₁).relIndex (centerIn U₂) := by
    simp only [Subgroup.relIndex, Subgroup.index_eq_card]
    exact Nat.card_congr <| Quotient.congr eK.toEquiv fun k₁ k₂ ↦ by
      simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Equiv.coe_fn_mk, eK]
      change (k₁⁻¹ * k₂).1.1 ∈ H ↔ (k₁⁻¹ * k₂).1.1 ∈ centerIn U₁; rw [← GammaAt_inf_center U₁ g]
      exact ⟨fun h ↦ ⟨h, ((Subgroup.ext_iff.mp hψ_ker (k₁⁻¹ * k₂).1).mp (k₁⁻¹ * k₂).2).1⟩, fun h ↦ h.1⟩
  change H'.index = _
  rw [index_eq_relIndex_mul_index_map ψ hψ_surj H' fun k hk x ↦
    Subtype.ext ((Subgroup.mem_center_iff.mp ((Subgroup.ext_iff.mp hψ_ker k).mp hk).1) x.1),
    hZ_idx, hψ_map]; rfl

omit [NumberField.IsTotallyReal F] in
private def conjToU (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    GammaAt U g₀ →* U where
  toFun γ := ⟨g₀⁻¹ * diagEmb γ.1 * g₀, by
    obtain ⟨v, hv, hvg⟩ := γ.2.2; have hvg' : g₀ * v * g₀⁻¹ = diagEmb γ.1 := hvg
    rw [show g₀⁻¹ * diagEmb γ.1 * g₀ = v from by rw [← hvg']; group]; exact hv⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp only [Subgroup.coe_mul, map_mul]; group)

omit [NumberField.IsTotallyReal F] in
private def doubleCosetProj {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hle : U₁ ≤ U₂) :
    DoubleCosetSpace (F := F) U₁ → DoubleCosetSpace (F := F) U₂ :=
  Quotient.map' id fun _ _ ⟨γ, hγ, u, hu, h⟩ ↦ ⟨γ, hγ, u, hle hu, h⟩

omit [NumberField.IsTotallyReal F] in
private def cosetToFiber {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hle : U₁ ≤ U₂)
    (d₂ : DoubleCosetSpace (F := F) U₂) :
    U₂ ⧸ U₁.subgroupOf U₂ → {d₁ : DoubleCosetSpace (F := F) U₁ // doubleCosetProj hle d₁ = d₂} :=
  Quotient.lift (fun u ↦ ⟨Quotient.mk (doubleCosetSetoid U₁) (d₂.out * u.1), by
    rw [← Quotient.out_eq d₂]; exact Quotient.sound ⟨1, one_mem _, u.1⁻¹, inv_mem u.2, by simp [mul_assoc]⟩⟩)
    fun u₁ u₂ hu ↦ Subtype.ext <| Quotient.sound
      ⟨1, one_mem _, u₁.1⁻¹ * u₂.1, (QuotientGroup.leftRel_apply (s := U₁.subgroupOf U₂)).mp hu, by simp [mul_assoc]⟩

omit [NumberField.IsTotallyReal F] in
private def fiberMap {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hle : U₁ ≤ U₂)
    (d₂ : DoubleCosetSpace (F := F) U₂) :
    @MulAction.orbitRel.Quotient (GammaAt U₂ d₂.out) (U₂ ⧸ U₁.subgroupOf U₂) _
      (MulAction.compHom _ (conjToU U₂ d₂.out)) →
      {d₁ : DoubleCosetSpace (F := F) U₁ // doubleCosetProj hle d₁ = d₂} :=
  let _ : MulAction (GammaAt U₂ d₂.out) (U₂ ⧸ U₁.subgroupOf U₂) := MulAction.compHom _ (conjToU U₂ d₂.out)
  Quotient.lift (cosetToFiber hle d₂) fun x₁ x₂ ⟨γ, hγ⟩ ↦ by
    revert hγ; refine Quotient.inductionOn₂' x₁ x₂ fun u₁ u₂ hγ ↦ ?_
    have hmem : (conjToU U₂ d₂.out γ * u₂).1⁻¹ * u₁.1 ∈ U₁ :=
      (QuotientGroup.eq (a := conjToU U₂ d₂.out γ * u₂) (b := u₁)).mp hγ
    refine Subtype.ext <| Quotient.sound ⟨γ.1⁻¹, inv_mem γ.2.1,
      ((conjToU U₂ d₂.out γ * u₂).1⁻¹ * u₁.1)⁻¹, inv_mem hmem, ?_⟩
    simp only [conjToU, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, map_inv]; group

omit [NumberField.IsTotallyReal F] in
private theorem fiberMap_bijective {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hle : U₁ ≤ U₂)
    (d₂ : DoubleCosetSpace (F := F) U₂) : Function.Bijective (fiberMap hle d₂) := by
  let _ : MulAction (GammaAt U₂ d₂.out) (U₂ ⧸ U₁.subgroupOf U₂) := MulAction.compHom _ (conjToU U₂ d₂.out)
  constructor
  · intro o₁ o₂; refine Quotient.inductionOn₂' o₁ o₂ fun x₁ x₂ ↦ ?_
    refine Quotient.inductionOn₂' x₁ x₂ fun u₁ u₂ ho ↦ ?_
    obtain ⟨γ, hγ, v, hv, hgv⟩ := Quotient.exact (congrArg Subtype.val ho)
    have hγ₂ : γ ∈ GammaAt U₂ d₂.out := ⟨hγ, u₂.1 * v⁻¹ * u₁.1⁻¹,
      mul_mem (mul_mem u₂.2 (inv_mem (hle hv))) (inv_mem u₁.2), by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        have h1 : diagEmb γ = d₂.out * u₂.1 * v⁻¹ * u₁.1⁻¹ * d₂.out⁻¹ := by
          have := congrArg (· * (d₂.out * u₁.1 * v)⁻¹) hgv; simpa [mul_assoc] using this.symm
        rw [h1]; group⟩
    refine Quotient.sound' ⟨⟨γ⁻¹, inv_mem hγ₂⟩,
      (QuotientGroup.eq (a := conjToU U₂ d₂.out ⟨γ⁻¹, inv_mem hγ₂⟩ * u₂) (b := u₁)).mpr ?_⟩
    change (conjToU U₂ d₂.out ⟨γ⁻¹, inv_mem hγ₂⟩ * u₂).1⁻¹ * u₁.1 ∈ U₁
    simp only [conjToU, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, map_inv]
    have hinv : u₂.1⁻¹ * d₂.out⁻¹ = v⁻¹ * u₁.1⁻¹ * d₂.out⁻¹ * (diagEmb γ)⁻¹ := by rw [← mul_inv_rev, hgv]; group
    rw [show ((d₂.out⁻¹ * (diagEmb γ)⁻¹ * d₂.out * u₂.1)⁻¹ * u₁.1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (u₂.1⁻¹ * d₂.out⁻¹) * diagEmb γ * d₂.out * u₁.1 by group, hinv]
    group; simpa using inv_mem hv
  · intro ⟨d₁, hd₁⟩
    obtain ⟨γ, hγ, u, hu, hgu⟩ := Quotient.exact ((Quotient.out_eq d₂).trans
      (hd₁.symm.trans (congrArg (doubleCosetProj hle) (Quotient.out_eq d₁).symm)))
    refine ⟨@Quotient.mk _ (MulAction.orbitRel _ _) (QuotientGroup.mk ⟨u, hu⟩), Subtype.ext ?_⟩
    dsimp only; conv_rhs => rw [← Quotient.out_eq d₁]
    exact Quotient.sound ⟨γ, hγ, 1, one_mem _, by simpa [mul_assoc] using hgu⟩

omit [NumberField.IsTotallyReal F] in
private theorem stabilizer_coset_eq {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (u : U₂) :
    @MulAction.stabilizer (GammaAt U₂ g₀) (U₂ ⧸ U₁.subgroupOf U₂) _
        (MulAction.compHom _ (conjToU U₂ g₀)) (QuotientGroup.mk u) =
      (GammaAt U₁ (g₀ * u.1)).subgroupOf (GammaAt U₂ g₀) := by
  let _ : MulAction (GammaAt U₂ g₀) (U₂ ⧸ U₁.subgroupOf U₂) := MulAction.compHom _ (conjToU U₂ g₀)
  ext γ; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
  change QuotientGroup.mk (conjToU U₂ g₀ γ * u) = QuotientGroup.mk u ↔ _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf,
    show ((conjToU U₂ g₀ γ * u)⁻¹ * u : U₂).1 = u.1⁻¹ * (g₀⁻¹ * diagEmb γ.1⁻¹ * g₀) * u.1 by
      simp only [InvMemClass.coe_inv, Subgroup.coe_mul, conjToU, MonoidHom.coe_mk, OneHom.coe_mk, map_inv]; group]
  simp only [GammaAt, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun h ↦ ⟨γ.2.1, (u.1⁻¹ * (g₀⁻¹ * diagEmb γ.1⁻¹ * g₀) * u.1)⁻¹, inv_mem h, by rw [map_inv]; group⟩,
    fun ⟨_, v, hv, hv_eq⟩ ↦ ?_⟩
  rw [show u.1⁻¹ * (g₀⁻¹ * diagEmb γ.1⁻¹ * g₀) * u.1 = v⁻¹ from by rw [map_inv, ← hv_eq]; group]
  exact inv_mem hv

theorem peterssonInnerLevel_le_subgroup {k : ℤ} {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f g : AdelicFn F} (hf : f ∈ CuspForms k U₂) (hg : g ∈ CuspForms k U₂) :
    ((centerIn U₁).relIndex (centerIn U₂) : ℂ) * peterssonInnerLevel k U₁ f g =
      (U₁.relIndex U₂ : ℂ) * peterssonInnerLevel k U₂ f g := by
  classical
  have hopen₂ := Subgroup.isOpen_mono hle hopen₁
  have hcpt₁ := hcpt₂.of_isClosed_subset (Subgroup.isClosed_of_isOpen U₁ hopen₁) hle
  have hf₁ : f ∈ CuspForms k U₁ := ⟨ModularForms_antitone k hle hf.1, hf.2⟩
  have hg₁ : g ∈ CuspForms k U₁ := ⟨ModularForms_antitone k hle hg.1, hg.2⟩
  let _ := @Fintype.ofFinite _ (finite_doubleCosetSpace_of_isOpen (F := F) hopen₁)
  let _ := @Fintype.ofFinite _ (finite_doubleCosetSpace_of_isOpen (F := F) hopen₂)
  let _ := @Fintype.ofFinite _ (finite_quotient_of_le hle hopen₁ hcpt₂)
  simp only [peterssonInnerLevel, rawAdelicIntegral, finsum_eq_sum_of_fintype]
  rw [Finset.mul_sum, ← Fintype.sum_fiberwise (doubleCosetProj hle), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  let g₀ := d₂.out; let G := GammaAt U₂ g₀; let X := U₂ ⧸ U₁.subgroupOf U₂
  let _ : MulAction G X := MulAction.compHom _ (conjToU U₂ g₀)
  let _ := @Fintype.ofFinite (MulAction.orbitRel.Quotient G X) (Finite.of_surjective _ Quotient.mk_surjective)
  let I₂ := ∫ z, peterssonIntegrand k f g z g₀ ∂(quotMeasureAt U₂ g₀)
  have hfiber_val : ∀ o : MulAction.orbitRel.Quotient G X, ((centerIn U₁).relIndex (centerIn U₂) : ℂ) *
        ∫ z, peterssonIntegrand k f g z (fiberMap hle d₂ o).1.out ∂(quotMeasureAt U₁ (fiberMap hle d₂ o).1.out) =
      (Nat.card (MulAction.orbit G o.out) : ℂ) * I₂ := fun o ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective o.out
    have hrel : (doubleCosetSetoid (F := F) U₁).r (g₀ * u.1) (fiberMap hle d₂ o).1.out := by
      refine Quotient.exact (Quotient.out_eq _ ▸ Eq.symm ?_)
      conv_lhs => rw [← Quotient.out_eq o, ← hu]
      dsimp only [g₀, G, X, fiberMap, cosetToFiber]; rfl
    have hinv_u : ∀ z, peterssonIntegrand k f g z (g₀ * u.1) = peterssonIntegrand k f g z g₀ := fun z ↦ by
      simp only [peterssonIntegrand, mem_invariantSubmodule_iff.mp hf.1.1.1.2 u.1 u.2 z g₀,
        mem_invariantSubmodule_iff.mp hg.1.1.1.2 u.1 u.2 z g₀]
    have hPG_inv : ∀ γ ∈ PGammaAt U₂ (g₀ * u.1), ∀ z,
        peterssonIntegrand k f g (γ • z) g₀ = peterssonIntegrand k f g z g₀ := fun q ⟨γ, ⟨hγ_pos, v, hv, hv_eq⟩, hγq⟩ z ↦ by
      rw [show q • z = γ • z from by rw [← hγq, pgl2Mk_smul], ← hinv_u (γ • z), ← hinv_u z]
      have hdv : diagEmb γ * (g₀ * u.1) * v⁻¹ = g₀ * u.1 := by
        have : diagEmb γ = g₀ * u.1 * v * (g₀ * u.1)⁻¹ := hv_eq.symm; rw [this]; group
      conv_lhs => rw [← hdv]; exact peterssonIntegrand_smul_eq hf.1 hg.1 hγ_pos (inv_mem hv) z (g₀ * u.1)
    have hPG₂ : PGammaAt U₂ (g₀ * u.1) = PGammaAt U₂ g₀ := congrArg (Subgroup.map pgl2Mk) (GammaAt_mul_right g₀ u.2)
    have hquot₂ : quotMeasureAt U₂ (g₀ * u.1) = quotMeasureAt U₂ g₀ := congrArg (fun S : Subgroup (PGL2 F) ↦
      @MeasureTheory.Measure.cutoffMeasure S (HilbertHalfSpace F) ⊤ _ _ (@Measure.count S ⊤) volume) hPG₂
    have hidx_nat : (centerIn U₁).relIndex (centerIn U₂) * (PGammaAt U₁ (g₀ * u.1)).relIndex (PGammaAt U₂ g₀) =
        Nat.card (MulAction.orbit G o.out) := by
      rw [← hPG₂, ← relIndex_GammaAt_eq hle (g₀ * u.1), GammaAt_mul_right g₀ u.2, ← hu]
      change ((GammaAt U₁ (g₀ * u.1)).subgroupOf (GammaAt U₂ g₀)).index = _
      rw [← stabilizer_coset_eq g₀ u, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G (QuotientGroup.mk u)),
        ← Subgroup.index_eq_card]
    rw [integral_quotMeasureAt_congr_doubleCoset hopen₁ hcpt₁
      (fun h ↦ (continuous_peterssonIntegrand hf₁.1 hg₁.1 h).measurable)
      (fun γ hγ v hv z h ↦ peterssonIntegrand_smul_eq hf₁.1 hg₁.1 hγ hv z h) hrel]
    simp_rw [hinv_u]
    rw [integral_quotMeasureAt_subgroup_index hle hopen₁ hcpt₂
      (continuous_peterssonIntegrand hf.1 hg.1 g₀).measurable hPG_inv, hquot₂, hPG₂, ← mul_assoc, ← Nat.cast_mul, hidx_nat]
  have hcard_sum : ∑ o : MulAction.orbitRel.Quotient G X, Nat.card (MulAction.orbit G o.out) = U₁.relIndex U₂ := by
    have h1 : ∀ o : MulAction.orbitRel.Quotient G X, Nat.card (MulAction.orbit G o.out) =
        Fintype.card {x : X // Quotient.mk (MulAction.orbitRel G X) x = o} := fun o ↦ by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      have hq : (Quotient.mk (MulAction.orbitRel G X) x = o) ↔
          (Quotient.mk (MulAction.orbitRel G X) x = Quotient.mk (MulAction.orbitRel G X) o.out) := by
        rw [Quotient.out_eq]
      exact (Quotient.eq (r := MulAction.orbitRel G X)).symm.trans hq.symm
    simp_rw [h1, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel G X))),
      Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]; rfl
  rw [← Fintype.sum_bijective (fiberMap hle d₂) (fiberMap_bijective hle d₂) _ _ fun _ ↦ rfl,
    Finset.sum_congr rfl fun o _ ↦ hfiber_val o, ← Finset.sum_mul, ← Nat.cast_sum, hcard_sum]

end Lib.HilbertModularForms
