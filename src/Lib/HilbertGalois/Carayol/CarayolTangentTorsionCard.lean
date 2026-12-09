module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolTangentLwQuot
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}

lemma carayol_morita_torsion_card_complex {τ₀ : InfinitePlace F} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
    {ηn : Spec (CommRingCat.of ℂ) ⟶ S} (z : UpperHalfPlane)
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    (e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total))
    (he_ker : ∀ u, e_η u = 0 ↔ u ∈ L)
    (he_smul : ∀ c u, c • e_η u = e_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u))
    (he_hol_η : New.HolomorphicAt (fun w ↦ (e_η w).left) 0)
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F)) :
    Nat.card { y : Over.mk ηn ⟶ X.total //
        (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ X.quatAct U.q₁₁ = y } =
      Nat.card (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) ^ 2 := by
  let E := cmCompositum F d
  let _ : Field (𝓞 E ⧸ wE.asIdeal) := Ideal.Quotient.field wE.asIdeal
  obtain ⟨u_η, hu_exp, _⟩ := carayol_exists_uniformisation X ηn e_η he_ker he_hol_η
  have he_surj : Function.Surjective e_η := by
    intro y
    let η_obj : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := ηn
    obtain ⟨w, hw⟩ := u_η.surjective (η_obj.isGroupBaseChange.pointEquiv.symm y)
    refine ⟨w, ?_⟩
    rw [hu_exp] at hw
    exact η_obj.isGroupBaseChange.pointEquiv.symm.injective hw
  have hL_cm : ∀ c : 𝓞 E, ∀ u ∈ L, carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u ∈ L :=
    fun c u hu ↦ (he_ker _).mp <| by rw [← he_smul, (he_ker u).mpr hu, smul_zero]
  let Fcm := carayolFcm (τ₀ := τ₀) (d := d) z
  let _ : Module (𝓞 E) (carayolTangentSpace F) := Module.compHom (carayolTangentSpace F) Fcm
  let L_O := carayolLOSub τ₀ d z L hL_cm
  let L_w := carayolLwSub τ₀ d z L hL_cm wE
  let L_O_in : Submodule (𝓞 E) L_w := L_O.comap L_w.subtype
  let T_w_sub : AddSubgroup (Over.mk ηn ⟶ X.total) :=
    { carrier := { y | ∀ a ∈ wE.asIdeal, a • y = 0 }
      zero_mem' := fun a _ ↦ smul_zero a
      add_mem' := fun {y₁ y₂} h₁ h₂ a ha ↦ by rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
      neg_mem' := fun {y} hy a ha ↦ by rw [smul_neg, hy a ha, neg_zero] }
  let T_w := T_w_sub
  have hTw_equiv_Lw : (L_w ⧸ L_O_in) ≃+ T_w := by
    let ψ : L_w →+ T_w :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨e_η u, fun a ha ↦ by rw [he_smul]; exact (he_ker _).mpr (hu a ha)⟩
        map_zero' := Subtype.ext e_η.map_zero
        map_add' := fun ⟨u, _⟩ ⟨v, _⟩ ↦ Subtype.ext (e_η.map_add u v) }
    have hψ_ker : ψ.ker = L_O_in.toAddSubgroup := by
      ext ⟨u, hu⟩
      simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Subtype.ext_iff,
        ZeroMemClass.coe_zero, he_ker, Submodule.mem_toAddSubgroup, L_O_in, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact Iff.rfl
    have hψ_surj : Function.Surjective ψ := by
      intro ⟨y, hy⟩
      obtain ⟨u, rfl⟩ := he_surj y
      have hu : u ∈ L_w := fun a ha ↦ (he_ker _).mp <| by
        change e_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z a u) = 0
        rw [← he_smul]; exact hy a ha
      exact ⟨⟨u, hu⟩, rfl⟩
    exact (QuotientAddGroup.quotientAddEquivOfEq hψ_ker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hcard_Tw : Nat.card T_w = Nat.card (𝓞 E ⧸ wE.asIdeal) ^ 4 := by
    have h1 := Nat.card_congr
      (hTw_equiv_Lw.symm.trans (carayolLwQuotEquiv τ₀ d z L hL_cm wE)).toEquiv
    rw [h1, Nat.card_pi]
    simp [E]
  let T₁ := { y : Over.mk ηn ⟶ X.total // (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ X.quatAct U.q₁₁ = y }
  let T₂ := { y : Over.mk ηn ⟶ X.total // (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ X.quatAct U.q₂₂ = y }
  have hq_smul (q : 𝒪.carrier) (a : 𝓞 E) (y : Over.mk ηn ⟶ X.total) :
      a • (y ≫ X.quatAct q) = (a • y) ≫ X.quatAct q := by
    have hlin := X.quatAct_linear q
    rw [hlin.smul_comp]
  have hq_sub (q₁ q₂ : 𝒪.carrier) (y : Over.mk ηn ⟶ X.total) :
      y ≫ X.quatAct (q₁ - q₂) = y ≫ X.quatAct q₁ - y ≫ X.quatAct q₂ := by
    have hadd : ∀ a b, y ≫ X.quatAct (a + b) = y ≫ X.quatAct a + y ≫ X.quatAct b :=
      fun a b ↦ by rw [X.quatAct_add, AddMonObj.comp_add]
    let f : 𝒪.carrier →+ (Over.mk ηn ⟶ X.total) := AddMonoidHom.mk' (fun q ↦ y ≫ X.quatAct q) hadd
    exact f.map_sub q₁ q₂
  have hq_mem {y : Over.mk ηn ⟶ X.total} (hy : ∀ a ∈ wE.asIdeal, a • y = 0)
      {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 (wE.below F).asIdeal q) :
      y ≫ X.quatAct q = 0 := by
    obtain ⟨s, hs_mem, rfl⟩ := hq
    have hadd : ∀ a b, y ≫ X.quatAct (a + b) = y ≫ X.quatAct a + y ≫ X.quatAct b :=
      fun a b ↦ by rw [X.quatAct_add, AddMonObj.comp_add]
    let f : 𝒪.carrier →+ (Over.mk ηn ⟶ X.total) := AddMonoidHom.mk' (fun r ↦ y ≫ X.quatAct r) hadd
    change f (∑ p ∈ s, _) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hlin := X.quatAct_linear p.2
      change y ≫ X.quatAct (_ * p.2) = 0
      rw [X.quatAct_mul, ← Category.assoc, X.quatAct_int, New.ModuleObj.comp_smul, Category.comp_id,
        ← hlin.smul_comp]
      change ((algebraMap (𝓞 F) (𝓞 E) p.1) • y) ≫ X.quatAct p.2 = 0
      have hp_mem : algebraMap (𝓞 F) (𝓞 E) p.1 ∈ wE.asIdeal :=
        (New.FinPlace.mem_comap (f := algebraMap F _)).mp (hs_mem p hp)
      rw [hy _ hp_mem, AddMonObj.zero_comp]
  have _ := X.quatAct_linear U.q₁₁
  have _ := X.quatAct_linear U.q₂₂
  have _ := X.quatAct_linear U.q₁₂
  have _ := X.quatAct_linear U.q₂₁
  have h_split : T_w ≃ T₁ × T₂ :=
    { toFun := fun ⟨y, hy⟩ ↦
        (⟨y ≫ X.quatAct U.q₁₁, fun a ha ↦ by rw [hq_smul, hy a ha, AddMonObj.zero_comp], by
            have hk := hq_mem hy U.idem₁₁
            rwa [hq_sub, X.quatAct_mul, ← Category.assoc, sub_eq_zero] at hk⟩,
         ⟨y ≫ X.quatAct U.q₂₂, fun a ha ↦ by rw [hq_smul, hy a ha, AddMonObj.zero_comp], by
            have hk := hq_mem hy U.idem₂₂
            rwa [hq_sub, X.quatAct_mul, ← Category.assoc, sub_eq_zero] at hk⟩)
      invFun := fun ⟨⟨y₁, hy₁, _⟩, ⟨y₂, hy₂, _⟩⟩ ↦ ⟨y₁ + y₂, T_w_sub.add_mem hy₁ hy₂⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        have hk := hq_mem hy U.sum_one
        rw [hq_sub, X.quatAct_add, AddMonObj.comp_add, X.quatAct_one, Category.comp_id,
          sub_eq_zero] at hk
        exact hk
      right_inv := fun ⟨⟨y₁, hy₁, hy₁_q⟩, ⟨y₂, hy₂, hy₂_q⟩⟩ ↦ by
        have h12 : y₁ ≫ X.quatAct U.q₂₂ = 0 := by
          have hk := hq_mem hy₁ U.orth₂₁
          rwa [X.quatAct_mul, ← Category.assoc, hy₁_q] at hk
        have h21 : y₂ ≫ X.quatAct U.q₁₁ = 0 := by
          have hk := hq_mem hy₂ U.orth₁₂
          rwa [X.quatAct_mul, ← Category.assoc, hy₂_q] at hk
        have hL1 : (y₁ + y₂) ≫ X.quatAct U.q₁₁ = y₁ := by
          rw [AddMonObj.add_comp, hy₁_q, h21, add_zero]
        have hL2 : (y₁ + y₂) ≫ X.quatAct U.q₂₂ = y₂ := by
          rw [AddMonObj.add_comp, h12, hy₂_q, zero_add]
        exact Prod.ext (Subtype.ext hL1) (Subtype.ext hL2) }
  have h_swap : T₁ ≃ T₂ :=
    { toFun := fun ⟨y, hy, hy₁⟩ ↦
        ⟨y ≫ X.quatAct U.q₂₁, fun a ha ↦ by rw [hq_smul, hy a ha, AddMonObj.zero_comp], by
          have h1221 : (y ≫ X.quatAct U.q₂₁) ≫ X.quatAct U.q₁₂ = y := by
            have hk := hq_mem hy U.mul₁₂₂₁
            rwa [hq_sub, X.quatAct_mul, ← Category.assoc, hy₁, sub_eq_zero] at hk
          have hk := hq_mem (fun a ha ↦ by rw [hq_smul, hy a ha, AddMonObj.zero_comp] :
            ∀ a ∈ wE.asIdeal, a • (y ≫ X.quatAct U.q₂₁) = 0) U.mul₂₁₁₂
          rw [hq_sub, X.quatAct_mul, ← Category.assoc, h1221, sub_eq_zero] at hk
          exact hk.symm⟩
      invFun := fun ⟨y, hy, hy₂⟩ ↦
        ⟨y ≫ X.quatAct U.q₁₂, fun a ha ↦ by rw [hq_smul, hy a ha, AddMonObj.zero_comp], by
          have hk := hq_mem hy U.mul₁₁₁₂
          rwa [hq_sub, X.quatAct_mul, ← Category.assoc, sub_eq_zero] at hk⟩
      left_inv := fun ⟨y, hy, hy₁⟩ ↦ Subtype.ext <| by
        have hk := hq_mem hy U.mul₁₂₂₁
        rwa [hq_sub, X.quatAct_mul, ← Category.assoc, hy₁, sub_eq_zero] at hk
      right_inv := fun ⟨y, hy, hy₂⟩ ↦ Subtype.ext <| by
        have hk := hq_mem hy U.mul₂₁₁₂
        rwa [hq_sub, X.quatAct_mul, ← Category.assoc, hy₂, sub_eq_zero] at hk }
  have h_sq : Nat.card T₁ ^ 2 = Nat.card (𝓞 E ⧸ wE.asIdeal) ^ 4 := by
    have h1 := Nat.card_congr h_split
    rw [Nat.card_prod, ← Nat.card_congr h_swap, ← sq, hcard_Tw] at h1
    exact h1.symm
  have h_fin : Finite (𝓞 E ⧸ wE.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot wE.asIdeal wE.ne_bot
  nlinarith [sq_nonneg (Nat.card T₁ : ℤ), sq_nonneg (Nat.card (𝓞 E ⧸ wE.asIdeal) ^ 2 : ℤ)]

end Lib.HilbertGalois.Carayol
