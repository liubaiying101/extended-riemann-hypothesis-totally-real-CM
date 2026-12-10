module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqLie
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTors
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux0
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux2
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp

/-!
# Morita row annihilation

Proves `carayol_morita_ann_row`: each Morita row projection `z_u ≫ quatAct y q_op`
vanishes along Frobenius twist composed with `ψ₂`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField ComplexOrder DualNumber Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MoritaAnnRow

/-- Standalone Morita row annihilation lemma via `CarayolMoritaLocalEq` and Grassmann weighted count. -/
theorem carayol_morita_ann_row {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {v : Valuation ℂ NNReal} {p f K : ℕ} (hp : p.Prime) (hf : 1 ≤ f) [Fact p.Prime]
    [CharP (ResidueField v.valuationSubring) p]
    {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d))
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q)
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    {y y₁ y₂ : CarayolThetaObject X (Spec (CommRingCat.of v.valuationSubring))}
    {x₀ x₁ : CarayolThetaObject X (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
    {hx₀ : New.specMap (IsLocalRing.residue v.valuationSubring) ≫ y = x₀}
    {f₁ f₂ : ℕ}
    {hx₁ : New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₁).comp
      (IsLocalRing.residue v.valuationSubring)) ≫ y₁ = x₁}
    {qx₀ : New.IsGroupBaseChange (New.specMap (IsLocalRing.residue v.valuationSubring)) (y.pullbackMap hx₀)}
    {qx₁ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₁).comp
      (IsLocalRing.residue v.valuationSubring))) (y₁.pullbackMap hx₁)}
    (ψ₁ : y.groupScheme ⟶ y₁.groupScheme) (ψ₂ : y.groupScheme ⟶ y₂.groupScheme)
    [New.IsIsogeny ψ₁] [New.IsIsogeny ψ₂]
    {g₁ : x₀.groupScheme ⟶ x₁.groupScheme}
    (hg₁ : CarayolTwistedReduction qx₀ qx₁ ψ₁ g₁)
    {ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring}
    (hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
    {q₁₁ : 𝒪.carrier} (hquat₁₁ : New.IsLinear (R := 𝓞 (cmCompositum F d)) (y.quatAct q₁₁))
    {L_Y : ResidueField v.valuationSubring →+
      (New.specOver v.valuationSubring (TrivSqZeroExt (ResidueField v.valuationSubring)
        (ResidueField v.valuationSubring)) ⟶ y.groupScheme)}
    (hL_Y : CarayolMoritaIsLieLine y.quatAct q₁₁ ρ₀_k b₀ L_Y)
    (h_I_ker : ∀ a ∈ (w.below F).asIdeal ^ K, ρ₀_k (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    {S₁ : Type} [CommRing S₁] [Algebra v.valuationSubring S₁]
    [Module.Finite v.valuationSubring S₁] [Module.Flat v.valuationSubring S₁]
    (ι₁ : New.specOver v.valuationSubring S₁ ⟶ y.groupScheme) [IsClosedImmersion ι₁.left]
    (hι₁_univ : ∀ ⦃T : Over (Spec (CommRingCat.of v.valuationSubring))⦄ (w_t : T ⟶ y.groupScheme),
      (∃ z_t : T ⟶ New.specOver v.valuationSubring S₁, z_t ≫ ι₁ = w_t) ↔
        (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) • w_t = 0 ∧
        (∀ a ∈ (w.below F).asIdeal ^ K, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • w_t = 0) ∧
        w_t ≫ y.quatAct q₁₁ = w_t)
    {ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d α Q b) →+
      (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶ y.groupScheme)}
    (hψ_y_inj : Function.Injective ψ_y)
    (hψ_y_cm : ∀ (c : 𝓞 (cmCompositum F d)) u,
      ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) =
        c • ψ_y (QuotientAddGroup.mk u))
    (hψ_y_quat : ∀ (q : 𝒪.carrier) u,
      ψ_y (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q.val) * u)) =
        ψ_y (QuotientAddGroup.mk u) ≫ y.quatAct q)
    (h_cartier :
      ∀ {A' : Over (Spec (CommRingCat.of v.valuationSubring))} [New.IsAbelianScheme A']
        (ψ : y.groupScheme ⟶ A') [New.IsIsogeny ψ]
        (φ : y.groupScheme ⟶ y.groupScheme) [New.IsAdditive φ]
        {Z : Scheme} {i : Z ⟶ y.groupScheme.left} [IsClosedImmersion i],
        (∀ m, ψ_y m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of v.valuationSubring) ⟶ Z, l ≫ i = (ψ_y m ≫ φ).left) →
        ∀ {W : Over (Spec (CommRingCat.of v.valuationSubring))} (w' : W ⟶ y.groupScheme),
          w' ≫ ψ = 0 → ∃ l : W.left ⟶ Z, l ≫ i = (w' ≫ φ).left)
    (W_ker : Submodule (New.ResField w) (Fin 2 → New.ResField w))
    (hW_ker_eq : ∀ v_w : Fin 2 → New.ResField w, v_w ∈ W_ker ↔
      toUnit ((Over.map (New.specMap (IsLocalRing.residue v.valuationSubring))).obj
        (New.specOver (ResidueField v.valuationSubring) (ResidueField v.valuationSubring))) ≫
          ψ_y (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w) = 0)
    {A₁ A₂ : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))}
    (h_sup_w : carayolSplitSubmoduleEquiv w hw_q A₁ ⊔ W_ker = carayolSplitSubmoduleEquiv w hw_q A₂ ⊔ W_ker)
    (h_dim₁ : p ^ f₁ = w.q ^ (2 - Module.finrank (New.ResField (w.below F)) A₁))
    (h_dim₂ : p ^ f₂ = w.q ^ (2 - Module.finrank (New.ResField (w.below F)) A₂))
    {ψ_y₁ : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d α Q b) →+
      (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶ y₁.groupScheme)}
    (hψ_y₁_inj : Function.Injective ψ_y₁)
    (hψ₁_comp : ∀ u, ψ_y (QuotientAddGroup.mk u) ≫ ψ₁ =
      ψ_y₁ (QuotientAddGroup.mk (u * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val)))
    (hψ₂_kill : ∀ v_w ∈ carayolSplitSubmoduleEquiv w hw_q A₂,
      ψ_y (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w) ≫ ψ₂ = 0)
    (hσ_mem : ∀ v_w : Fin 2 → New.ResField w,
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) •
        ψ_y (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w) = 0 ∧
      (∀ a ∈ (w.below F).asIdeal ^ K, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a •
        ψ_y (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w) = 0) ∧
      ψ_y (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w) ≫ y.quatAct q₁₁ =
        ψ_y (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w))
    {e_u : 𝓞 F} (heu_mul : ∀ a ∈ (w.below F).asIdeal ^ K, (p : 𝓞 F) ^ (2 * f) ∣ e_u * a)
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra (ResidueField v.valuationSubring) B]
    (res : B →ₐ[ResidueField v.valuationSubring] ResidueField v.valuationSubring)
    {u : New.specOver (ResidueField v.valuationSubring) B ⟶ x₀.groupScheme}
    (hu : u ≫ g₁ = 0)
    (hau_pN : ((p : 𝓞 (cmCompositum F d)) ^ (2 * f)) • qx₀.pointEquiv u = 0)
    (q_op : 𝒪.carrier)
    (hq_id : (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u •
        qx₀.pointEquiv ((star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) • u)) ≫
        y.quatAct q_op ≫ y.quatAct q₁₁ =
      (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u •
        qx₀.pointEquiv ((star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) • u)) ≫
        y.quatAct q_op)
    (h_row : ∀ s_m, s_m * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b →
      ∃ v_w ∈ carayolSplitSubmoduleEquiv w hw_q A₁,
        QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q_op.val) *
          (carayolCMInclAdelic D (cmCompositum F d) (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
            (((star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) :
              𝓞 (cmCompositum F d)) : cmCompositum F d)) * s_m)) =
          carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w) :
    (carayolFrobeniusTwist (IsLocalRing.residue v.valuationSubring) p f₂).app
        (New.specOver (ResidueField v.valuationSubring) B) ≫
      ((algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u •
        qx₀.pointEquiv ((star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) • u)) ≫
        y.quatAct q_op) ≫ ψ₂ = 0 := by
  let V := v.valuationSubring; let k := ResidueField V; let π := IsLocalRing.residue V
  let E := cmCompositum F d; let β := carayolHalfInt F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  let σ_w := carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w
  have hσ_inj := carayolMoritaSectionMap_injective α Q b w hw_not_neg φ_v hφ_w
  let a_u := qx₀.pointEquiv u
  let z_u := algebraMap (𝓞 F) (𝓞 E) e_u • qx₀.pointEquiv ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • u)
  let z_pt := z_u ≫ y.quatAct q_op
  have hz_u_I (a : 𝓞 F) (ha : a ∈ (w.below F).asIdeal ^ K) : algebraMap (𝓞 F) (𝓞 E) a • z_u = 0 := by
    obtain ⟨k_a, hk_a⟩ := heu_mul a ha
    have hk_E : algebraMap (𝓞 F) (𝓞 E) a * algebraMap (𝓞 F) (𝓞 E) e_u =
        (p : 𝓞 E) ^ (2 * f) * algebraMap (𝓞 F) (𝓞 E) k_a := by
      rw [← map_mul, mul_comm a, hk_a, map_mul, map_pow, map_natCast]
    have hp_comm : (p : 𝓞 E) ^ (2 * f) • qx₀.pointEquiv ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • u) =
        (star β - (b₀ : 𝓞 E)) ^ (2 * f) • ((p : 𝓞 E) ^ (2 * f) • a_u) := by
      dsimp only [a_u]; rw [← map_smul, ← map_smul, smul_smul, mul_comm ((p : 𝓞 E) ^ (2 * f)), ← smul_smul, map_smul]
    rw [smul_smul, hk_E, mul_comm ((p : 𝓞 E) ^ (2 * f)), mul_smul, hp_comm, hau_pN, smul_zero, smul_zero]
  have hz_d : (β - (b₀ : 𝓞 E)) ^ (2 * f) • z_pt = 0 := by
    dsimp only [z_pt]; rw [← (y.quatAct_isLinear q_op).smul_comp]
    obtain ⟨k_p, hk_p⟩ := hdvd
    have hp_st : (β - (b₀ : 𝓞 E)) ^ (2 * f) • z_u =
        algebraMap (𝓞 F) (𝓞 E) e_u • (((β - (b₀ : 𝓞 E)) * (star β - (b₀ : 𝓞 E))) ^ (2 * f) • a_u) := by
      dsimp only [z_u, a_u]; rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, smul_smul, smul_smul, smul_smul]
      exact congrArg (fun c : 𝓞 E ↦ qx₀.pointEquiv (c • u))
        (by rw [mul_pow, mul_comm ((β - (b₀ : 𝓞 E)) ^ (2 * f)), mul_assoc])
    rw [hp_st, hk_p, mul_pow, mul_comm ((p : 𝓞 E) ^ (2 * f)), mul_smul, hau_pN, smul_zero, smul_zero, AddMonObj.zero_comp]
  have hz_I (a : 𝓞 F) (ha : a ∈ (w.below F).asIdeal ^ K) : algebraMap (𝓞 F) (𝓞 E) a • z_pt = 0 := by
    dsimp only [z_pt]; rw [← (y.quatAct_isLinear q_op).smul_comp, hz_u_I a ha, AddMonObj.zero_comp]
  have hB_charP : (p : B) = 0 := New.Variety.natCast_eq_zero_of_over_charP (l := p) (New.specOver k B).hom
  obtain ⟨t, -, h_loc⟩ := carayol_exists_isLocalEquation_pow_sectionCount rfl
    hquat₁₁ hL_Y (by rw [← RingHom.mem_ker, hker_ρk]; exact Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hβ_w (2 * f)))
    hcop.pow_left h_I_ker ι₁ hι₁_univ ψ_y hψ_y_inj h_cartier z_pt hz_d hz_I hq_id res
  let c₁ : ↥(carayolSplitSubmoduleEquiv w hw_q A₁) → (carayolAdelicAlg D E ⧸ ℳ) := fun v_w ↦ σ_w v_w.1
  let c₂ : ↥(carayolSplitSubmoduleEquiv w hw_q A₂) → (carayolAdelicAlg D E ⧸ ℳ) := fun v_w ↦ σ_w v_w.1
  have hloc₁ := h_loc c₁ (hσ_inj.comp Subtype.val_injective) (fun v_w ↦ hσ_mem v_w.1)
  have hloc₂ := h_loc c₂ (hσ_inj.comp Subtype.val_injective) (fun v_w ↦ hσ_mem v_w.1)
  let υ : y.groupScheme ⟶ y.groupScheme :=
    (algebraMap (𝓞 F) (𝓞 E) e_u • ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • 𝟙 y.groupScheme)) ≫ y.quatAct q_op
  let υ_M : (carayolAdelicAlg D E ⧸ ℳ) → (carayolAdelicAlg D E ⧸ ℳ) := fun m ↦
    QuotientAddGroup.mk (carayolDiagEmbE D E (quatMap (algebraMap F E) q_op.val) *
      (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) ((algebraMap (𝓞 F) (𝓞 E) e_u : 𝓞 E) : E)) *
        (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (((star β - (b₀ : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E)) * m.out)))
  have hυ_pt (m : carayolAdelicAlg D E ⧸ ℳ) : ψ_y m ≫ υ = ψ_y (υ_M m) := by
    have hm_out : ψ_y m = ψ_y (QuotientAddGroup.mk m.out) := congrArg ψ_y (QuotientAddGroup.out_eq' m).symm
    dsimp only [υ, υ_M]; rw [← Category.assoc, New.ModuleObj.comp_smul, New.ModuleObj.comp_smul,
      Category.comp_id, hm_out, ← hψ_y_cm, ← hψ_y_cm, ← hψ_y_quat]
  have hυ_into (m : carayolAdelicAlg D E ⧸ ℳ) (hm : ψ_y m ≫ ψ₁ = 0) : υ_M m ∈ Set.range c₁ := by
    obtain ⟨v_w, hv_mem, hv_eq⟩ := h_row m.out (by
      have h0 : ψ_y₁ (QuotientAddGroup.mk
          (m.out * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val)) = 0 := by
        rw [← hψ₁_comp m.out, QuotientAddGroup.out_eq']; exact hm
      exact (QuotientAddGroup.eq_zero_iff _).mp (hψ_y₁_inj (h0.trans (map_zero _).symm)))
    let e_bar : New.ResField w := IsLocalRing.residue (New.LocInt w)
      ⟨algebraMap E (New.LocField w) ((algebraMap (𝓞 F) (𝓞 E) e_u : 𝓞 E) : E),
        New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w.intValuation_le_one _)⟩
    refine ⟨⟨e_bar • v_w, Submodule.smul_mem _ _ hv_mem⟩, ?_⟩
    change σ_w (e_bar • v_w) = υ_M m
    rw [← carayolMoritaSectionMap_cmMul_F 𝒪 α Q b w hw_not_neg φ_v hφ_w (algebraMap (𝓞 F) (𝓞 E) e_u) v_w]
    have hcomm_cm (c_el : E) (z_el : carayolAdelicAlg D E) :
        carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) c_el) * z_el =
          z_el * carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) c_el) := by
      rcases z_el with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic, mul_comm]
    apply hψ_y_inj
    dsimp only [υ_M]
    rw [hψ_y_cm (algebraMap (𝓞 F) (𝓞 E) e_u) _]
    change algebraMap (𝓞 F) (𝓞 E) e_u • ψ_y (σ_w v_w) = _
    rw [← hv_eq, ← hψ_y_cm (algebraMap (𝓞 F) (𝓞 E) e_u) _, ← mul_assoc,
      hcomm_cm ((algebraMap (𝓞 F) (𝓞 E) e_u : 𝓞 E) : E), mul_assoc]
  have hvan₁ : New.Variety.VanishesAlong (a_u ≫ ψ₁) (New.Variety.frobPow hB_charP f₁) :=
    (New.Variety.vanishesAlong_iff ((carayolFrobeniusTwist π p f₁).app (New.specOver k B))
      (New.Variety.comp_absFrobenius f₁ (.mk _) (𝟙 _))).mpr (by rw [← hg₁.pointEquiv_comp u, hu, map_zero])
  let u₀ := toUnit ((Over.map (New.specMap π)).obj (New.specOver k k))
  let rhs := (Over.map (New.specMap π)).map (New.specOver.map res) ≫ z_pt
  have ht_pow₁ : (t ^ Nat.card {i : ↥(carayolSplitSubmoduleEquiv w hw_q A₁) // u₀ ≫ ψ_y (c₁ i) = rhs}) ^ (p ^ f₁) = 0 :=
    hloc₁.map_eq_zero ψ₁ υ hυ_pt (by
      have h0 : a_u ≫ (algebraMap (𝓞 F) (𝓞 E) e_u • ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • 𝟙 y.groupScheme)) =
          algebraMap (𝓞 F) (𝓞 E) e_u • qx₀.pointEquiv ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • u) := by
        dsimp only [a_u]
        rw [New.ModuleObj.comp_smul, New.ModuleObj.comp_smul, Category.comp_id, map_smul]
      change a_u ≫ (_ ≫ y.quatAct q_op) = z_u ≫ y.quatAct q_op
      rw [← Category.assoc, h0])
      hυ_into hvan₁
  have hcount_eq : p ^ f₁ * Nat.card {i : ↥(carayolSplitSubmoduleEquiv w hw_q A₁) // u₀ ≫ ψ_y (c₁ i) = rhs} =
      p ^ f₂ * Nat.card {i : ↥(carayolSplitSubmoduleEquiv w hw_q A₂) // u₀ ≫ ψ_y (c₂ i) = rhs} := by
    have hsub (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
        Nat.card {i : ↥(carayolSplitSubmoduleEquiv w hw_q A) // u₀ ≫ ψ_y (σ_w i.1) = rhs} =
          Nat.card {v_w : Fin 2 → New.ResField w // v_w ∈ carayolSplitSubmoduleEquiv w hw_q A ∧
            u₀ ≫ ψ_y (σ_w v_w) = rhs} :=
      Nat.card_congr ⟨fun i ↦ ⟨i.1.1, i.1.2, i.2⟩, fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hsub A₁, hsub A₂, h_dim₁, h_dim₂,
      ← carayolSplitSubmoduleEquiv_finrank w hw_q A₁, ← carayolSplitSubmoduleEquiv_finrank w hw_q A₂]
    by_cases hex : ∃ a₀ : Fin 2 → New.ResField w, u₀ ≫ ψ_y (σ_w a₀) = rhs
    · obtain ⟨a₀, ha₀⟩ := hex
      have hrhs (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
          Nat.card {v_w : Fin 2 → New.ResField w // v_w ∈ A ∧ u₀ ≫ ψ_y (σ_w v_w) = rhs} =
            Nat.card {v_w : Fin 2 → New.ResField w // v_w ∈ A ∧ v_w - a₀ ∈ W_ker} := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun v_w ↦ and_congr_right fun _ ↦ ?_)
        have hadd : u₀ ≫ ψ_y (σ_w (v_w - a₀)) + u₀ ≫ ψ_y (σ_w a₀) = u₀ ≫ ψ_y (σ_w v_w) := by
          rw [← AddMonObj.comp_add, ← map_add, ← map_add, sub_add_cancel]
        rw [hW_ker_eq]
        exact ⟨fun heq ↦ add_right_cancel (b := u₀ ≫ ψ_y (σ_w a₀))
            (by rw [hadd, heq, ← ha₀, zero_add]),
          fun h0 ↦ by rw [← hadd, h0, zero_add, ha₀]⟩
      rw [hrhs, hrhs]
      have hc1 := carayol_grassmann_weighted_count w (carayolSplitSubmoduleEquiv w hw_q A₁) W_ker a₀
      have hc2 := carayol_grassmann_weighted_count w (carayolSplitSubmoduleEquiv w hw_q A₂) W_ker a₀
      rw [h_sup_w] at hc1; exact hc1.trans hc2.symm
    · have hempty (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
          IsEmpty {v_w : Fin 2 → New.ResField w // v_w ∈ A ∧ u₀ ≫ ψ_y (σ_w v_w) = rhs} :=
        ⟨fun ⟨v_w, _, hv⟩ ↦ hex ⟨v_w, hv⟩⟩
      have := hempty (carayolSplitSubmoduleEquiv w hw_q A₁)
      have := hempty (carayolSplitSubmoduleEquiv w hw_q A₂)
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, mul_zero, mul_zero]
  have ht_pow₂ : New.Variety.frobPow hB_charP f₂
      (t ^ Nat.card {i : ↥(carayolSplitSubmoduleEquiv w hw_q A₂) // u₀ ≫ ψ_y (c₂ i) = rhs}) = 0 := by
    change (t ^ _) ^ (p ^ f₂) = 0
    rw [← pow_mul, mul_comm _ (p ^ f₂), ← hcount_eq, mul_comm (p ^ f₁), pow_mul]; exact ht_pow₁
  exact (New.Variety.vanishesAlong_iff ((carayolFrobeniusTwist π p f₂).app (New.specOver k B))
    (New.Variety.comp_absFrobenius f₂ (.mk _) (𝟙 _))).mp
    (hloc₂.vanishesAlong ψ₂ (fun i ↦ hψ₂_kill i.1 i.2) ht_pow₂)

end MoritaAnnRow

end Lib.HilbertGalois.Carayol
