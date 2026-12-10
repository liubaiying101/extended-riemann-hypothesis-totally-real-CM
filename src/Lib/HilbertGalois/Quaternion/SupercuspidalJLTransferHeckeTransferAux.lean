module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeKill
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Lib.HilbertGalois.Quaternion.IndefQuatHecke
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAwayOp
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeConv
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeIdemp
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeTransferBase
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary commutativity, indicator, and restriction helpers for `HeckeTransfer`
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
  Module Submodule LinearMap DoubleCoset
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma isQuatTestFn_doubleCoset (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (g₀ : D.QuatAdelic) :
    IsQuatTestFn D K (fun g ↦ if g ∈ doubleCoset g₀ (K : Set _) K then 1 else 0) := by
  have _ := finite_decompQuotient_quat hopen hcpt g₀
  have hmem_iff (x : D.QuatAdelic) :
      x ∈ doubleCoset g₀ (K : Set _) K ↔ ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * g₀ * k₂ :=
    mem_doubleCoset
  refine ⟨fun u hu g ↦ if_congr ((hmem_iff (u * g)).trans <|
      ⟨fun ⟨k₁, hk₁, k₂, hk₂, h⟩ ↦ (hmem_iff g).mpr ⟨u⁻¹ * k₁, K.mul_mem (K.inv_mem hu) hk₁, k₂, hk₂,
          by simp only [mul_assoc, ← h]; group⟩,
        fun hg ↦ let ⟨k₁, hk₁, k₂, hk₂, h⟩ := (hmem_iff g).mp hg
          ⟨u * k₁, K.mul_mem hu hk₁, k₂, hk₂, by simp only [mul_assoc, h]⟩⟩) rfl rfl,
    fun u hu g ↦ if_congr ((hmem_iff (g * u)).trans <|
      ⟨fun ⟨k₁, hk₁, k₂, hk₂, h⟩ ↦ (hmem_iff g).mpr ⟨k₁, hk₁, k₂ * u⁻¹, K.mul_mem hk₂ (K.inv_mem hu),
          by rw [← mul_assoc, ← h]; group⟩,
       fun hg ↦ let ⟨k₁, hk₁, k₂, hk₂, h⟩ := (hmem_iff g).mp hg
          ⟨k₁, hk₁, k₂ * u, K.mul_mem hk₂ hu, by simp only [← mul_assoc, h]⟩⟩) rfl rfl, ?_⟩
  refine (Set.finite_range (fun q : DecompQuotient K K g₀ ↦
      QuotientGroup.mk (s := K) ((q.out : D.QuatAdelic) * g₀))).subset fun q hq ↦ ?_
  have hmem : q.out ∈ doubleCoset g₀ (K : Set _) K :=
    by_contra fun hn ↦ hq (by simp [hn])
  obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := (hmem_iff q.out).mp hmem
  let wq : DecompQuotient K K g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • K).subgroupOf K) ⟨k₁, hk₁⟩
  refine ⟨wq, ?_⟩
  rw [← QuotientGroup.out_eq' q]
  refine QuotientGroup.eq.mpr ?_
  have h_eq : (wq.out : D.QuatAdelic) = k₁ * (n : D.QuatAdelic) := by
    simpa [wq, Subgroup.coe_mul] using congrArg Subtype.val hn
  have hq_mem : ((wq.out : D.QuatAdelic) * g₀)⁻¹ * q.out =
      (g₀⁻¹ * ((n⁻¹ : K) : D.QuatAdelic) * g₀) * k₂ := by
    rw [h, h_eq]; change _ = (g₀⁻¹ * (n : D.QuatAdelic)⁻¹ * g₀) * k₂; group
  rw [hq_mem]
  exact K.mul_mem (conj_mem_of_stabilizer g₀ n⁻¹) hk₂

lemma quatConvOp_awayHeckeT_comm {D_inf : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {S : Finset (New.FinPlace F)} {m : ℕ} {K' K₀ : Subgroup D_inf.QuatAdelic}
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    {w : QuatWeight F} {p q : New.FinPlace F} (hpq : p ≠ q) (hp_v₀ : p ≠ v₀) (hp_S : p ∉ S)
    (hq_v₀ : q ≠ v₀) (hq_S : q ∉ S) {f : DefiniteQuatFn D_inf w} (hf : f ∈ DefiniteQuatForms D_inf w K₀) :
    quatConvOp D_inf w K₀
        (defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ p hp_v₀)
          (grpInd (New.localCongruence (Fin 2) v₀ m)))
        (quatConvOp D_inf w K₀
          (defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ q hq_v₀)
            (grpInd (New.localCongruence (Fin 2) v₀ m))) f) =
      quatConvOp D_inf w K₀
        (defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ q hq_v₀)
          (grpInd (New.localCongruence (Fin 2) v₀ m)))
        (quatConvOp D_inf w K₀
          (defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ p hp_v₀)
            (grpInd (New.localCongruence (Fin 2) v₀ m))) f) := by
  have hTp : IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ (φ_inf v₀)
      (awayHeckeT D_inf v₀ φ_inf K₀ p hp_v₀) (grpInd (New.localCongruence (Fin 2) v₀ m))) :=
    isQuatTestFn_defTestFn' D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
      (isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
        hK₀_char hmax_v₀ p hp_v₀)
      (isGrpTestFn_grpInd _)
  have hTq : IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ (φ_inf v₀)
      (awayHeckeT D_inf v₀ φ_inf K₀ q hq_v₀) (grpInd (New.localCongruence (Fin 2) v₀ m))) :=
    isQuatTestFn_defTestFn' D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
      (isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
        hK₀_char hmax_v₀ q hq_v₀)
      (isGrpTestFn_grpInd _)
  rw [quatConvOp_awayHeckeT_eq_quatHeckeT D_inf w v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le
      hK'_away hK₀_char hmax_v₀ p hp_v₀ (quatConvOp_mem_definiteQuatForms D_inf w K₀ hTq hf),
    quatConvOp_awayHeckeT_eq_quatHeckeT D_inf w v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le
      hK'_away hK₀_char hmax_v₀ q hq_v₀ (quatConvOp_mem_definiteQuatForms D_inf w K₀ hTp hf),
    quatConvOp_awayHeckeT_eq_quatHeckeT D_inf w v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le
      hK'_away hK₀_char hmax_v₀ q hq_v₀ hf,
    quatConvOp_awayHeckeT_eq_quatHeckeT D_inf w v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le
      hK'_away hK₀_char hmax_v₀ p hp_v₀ hf]
  exact quatHeckeT_comm D_inf hpq (φ_inf p) (φ_inf q) K₀ hK₀_open hK₀_cpt
    (isLocalProductAt_of_isMaximalCompactAt D_inf K₀ p (φ_inf p) (hmax p hp_v₀ hp_S))
    (isLocalProductAt_of_isMaximalCompactAt D_inf K₀ q (φ_inf q) (hmax q hq_v₀ hq_S)) hf.2.2

lemma indefConvOp_awayHeckeT_comm [NumberField.IsTotallyReal F]
    {D_inf D_v₀ : QuatAlg F} {τ₀ : InfinitePlace F} {v₀ : New.FinPlace F}
    {hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀}
    {φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    (hK_indef_open : IsOpen (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic))
    (hK_indef_cpt : IsCompact (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic))
    (hK_indef_max : ∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S →
      IsMaximalCompactAt D_v₀ (indefLevelSubgroup iso 𝒪₀ m) w_p (φ_indef w_p hw_p))
    {w : QuatWeight F} {p q : New.FinPlace F} (hpq : p ≠ q) (hp_v₀ : p ≠ v₀) (hp_S : p ∉ S)
    (hq_v₀ : q ≠ v₀) (hq_S : q ∉ S)
    {f : IndefQuatFn D_v₀ τ₀ w} (hf : f ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ w (indefLevelSubgroup iso 𝒪₀ m)) :
    indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
        (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ p hp_v₀) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m)))
        (indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
          (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ q hq_v₀) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f) =
      indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
        (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ q hq_v₀) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m)))
        (indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
          (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ p hp_v₀) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f) := by
  let K_indef := indefLevelSubgroup iso 𝒪₀ m
  have hTp : IsQuatTestFn D_v₀ K_indef (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ p hp_v₀)
      (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) := by
    rw [funext (indefTestFn_awayHeckeT_eq_doubleCoset iso 𝒪₀ m hp_v₀ hp_S)]
    exact isQuatTestFn_doubleCoset D_v₀ K_indef hK_indef_open hK_indef_cpt _
  have hTq : IsQuatTestFn D_v₀ K_indef (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ q hq_v₀)
      (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) := by
    rw [funext (indefTestFn_awayHeckeT_eq_doubleCoset iso 𝒪₀ m hq_v₀ hq_S)]
    exact isQuatTestFn_doubleCoset D_v₀ K_indef hK_indef_open hK_indef_cpt _
  have hq_mem := indefConvOp_mem_indefQuatForms D_v₀ τ₀ hsplit₀ w K_indef hTq hf
  have hp_mem := indefConvOp_mem_indefQuatForms D_v₀ τ₀ hsplit₀ w K_indef hTp hf
  rw [indefConvOp_awayHeckeT_eq_indefQuatHeckeT w iso 𝒪₀ m hK_indef_open hK_indef_cpt hsplit₀ p hp_v₀ hp_S hq_mem,
    indefConvOp_awayHeckeT_eq_indefQuatHeckeT w iso 𝒪₀ m hK_indef_open hK_indef_cpt hsplit₀ q hq_v₀ hq_S hf,
    indefConvOp_awayHeckeT_eq_indefQuatHeckeT w iso 𝒪₀ m hK_indef_open hK_indef_cpt hsplit₀ q hq_v₀ hq_S hp_mem,
    indefConvOp_awayHeckeT_eq_indefQuatHeckeT w iso 𝒪₀ m hK_indef_open hK_indef_cpt hsplit₀ p hp_v₀ hp_S hf]
  exact indefQuatHeckeT_comm D_v₀ τ₀ hpq (φ_indef p hp_v₀) (φ_indef q hq_v₀) K_indef hK_indef_open hK_indef_cpt
    (isLocalProductAt_of_isMaximalCompactAt D_v₀ K_indef p (φ_indef p hp_v₀) (hK_indef_max p hp_v₀ hp_S))
    (isLocalProductAt_of_isMaximalCompactAt D_v₀ K_indef q (φ_indef q hq_v₀) (hK_indef_max q hq_v₀ hq_S))
    (fun u hu z x ↦ hf.2.1 u hu z x)

lemma defTestFn_grpInd_away (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀) :
    defTestFn D_inf v₀ φ_v₀ (grpInd (K_away_inf D_inf v₀ K₀)) (grpInd (New.localCongruence (Fin 2) v₀ m)) =
      grpInd K₀ := by
  ext u
  have hmem : (quatProductEquiv D_inf v₀ u).1 ∈ K_away_inf D_inf v₀ K₀ ∧
      Units.map (φ_v₀.toMulEquiv : _ →* _) (D_inf.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m ↔
        u ∈ K₀ :=
    (mem_K₀_iff_product D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ u).symm
  change (if (quatProductEquiv D_inf v₀ u).1 ∈ K_away_inf D_inf v₀ K₀ then (1 : ℂ) else 0) *
      (if Units.map (φ_v₀.toMulEquiv : _ →* _) (D_inf.evalAt v₀ u) ∈
          New.localCongruence (Fin 2) v₀ m then (1 : ℂ) else 0) =
    if u ∈ K₀ then 1 else 0
  by_cases hA : (quatProductEquiv D_inf v₀ u).1 ∈ K_away_inf D_inf v₀ K₀
  · by_cases hB : Units.map (φ_v₀.toMulEquiv : _ →* _) (D_inf.evalAt v₀ u) ∈
        New.localCongruence (Fin 2) v₀ m
    · simp [hA, hB, hmem.mp ⟨hA, hB⟩]
    · simp [hA, hB, show u ∉ K₀ from fun hu ↦ hB (hmem.mpr hu).2]
  · simp [hA, show u ∉ K₀ from fun hu ↦ hA (hmem.mpr hu).1]

lemma indefTestFn_grpInd_away {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ) :
    indefTestFn iso (grpInd (K_away_inf D_inf v₀ K₀)) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m)) =
      grpInd (indefLevelSubgroup iso 𝒪₀ m) := by
  ext u
  have hiff : u ∈ indefLevelSubgroup iso 𝒪₀ m ↔
      (quatProductEquiv D_v₀ v₀ u).1 ∈ indefAwaySubgroup iso ∧
        D_v₀.evalAt v₀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m := Iff.rfl
  have h1 : ((quatProductEquiv D_v₀ v₀ u).1 ∈ indefAwaySubgroup iso) ↔
      (iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ u).1 ∈ K_away_inf D_inf v₀ K₀) :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ by dsimp at hyx; rw [← hyx, iso.toMulEquiv.symm_apply_apply]; exact hy,
     fun hy ↦ ⟨_, hy, iso.toMulEquiv.apply_symm_apply _⟩⟩
  simp only [indefTestFn, grpInd, hiff, h1]
  by_cases hA : iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ u).1 ∈ K_away_inf D_inf v₀ K₀ <;>
    by_cases hB : D_v₀.evalAt v₀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m <;> simp [hA, hB]

lemma mem_maxGenEigenspace_restrict {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ V} {T : End ℂ V} (hU : ∀ v ∈ U, T v ∈ U) (μ : ℂ) (x : U)
    (hx : x.1 ∈ End.maxGenEigenspace T μ) :
    x ∈ End.maxGenEigenspace (T.restrict hU) μ := by
  obtain ⟨N, hN⟩ := (End.mem_maxGenEigenspace T μ x.1).1 hx
  refine (End.mem_maxGenEigenspace (T.restrict hU) μ x).2 ⟨N, Subtype.ext ?_⟩
  have hpow (k : ℕ) (y : U) : (((T.restrict hU - μ • 1) ^ k) y).1 = ((T - μ • 1) ^ k) y.1 := by
    induction k generalizing y with | zero => simp | succ k ih => simp [pow_succ, mul_apply_eq_comp, ih]
  rw [hpow]; exact hN

lemma defTestFn_centerKill_zero_sub {D_inf : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {m : ℕ} {K' K₀ : Subgroup D_inf.QuatAdelic}
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    {w : QuatWeight F} {q_star : New.FinPlace F} (hq : q_star ≠ v₀)
    (hTT : IsGrpTestFn (K_away_inf D_inf v₀ K₀) (grpConv (K_away_inf D_inf v₀ K₀)
      (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq) (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq)))
    (hS : IsGrpTestFn (K_away_inf D_inf v₀ K₀) (awayHeckeS D_inf v₀ φ_inf K₀ q_star hq))
    (f : DefiniteQuatFn D_inf w) :
    quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀)
        (centerKillAway D_inf v₀ φ_inf K₀ q_star hq 0) (grpInd (New.localCongruence (Fin 2) v₀ m))) f =
      quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀)
          (grpConv (K_away_inf D_inf v₀ K₀) (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq)
            (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq))
          (grpInd (New.localCongruence (Fin 2) v₀ m))) f -
        (awayHeckeTCosetCard D_inf v₀ φ_inf K₀ q_star hq : ℂ) •
          quatConvOp D_inf w K₀ (defTestFn D_inf v₀ (φ_inf v₀)
            (awayHeckeS D_inf v₀ φ_inf K₀ q_star hq)
            (grpInd (New.localCongruence (Fin 2) v₀ m))) f :=
  quatConvOp_sub_smul D_inf w K₀ _ _ _ _
    (isQuatTestFn_defTestFn' D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
      hTT (isGrpTestFn_grpInd _))
    (isQuatTestFn_defTestFn' D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
      hS (isGrpTestFn_grpInd _))
    (fun u ↦ by simp [centerKillAway, defTestFn]; ring) f

lemma indefTestFn_centerKill_zero_sub {D_inf D_v₀ : QuatAlg F} {τ₀ : InfinitePlace F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    {w : QuatWeight F} {q_star : New.FinPlace F} (hq : q_star ≠ v₀)
    (hTT : IsGrpTestFn (K_away_inf D_inf v₀ K₀) (grpConv (K_away_inf D_inf v₀ K₀)
      (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq) (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq)))
    (hS : IsGrpTestFn (K_away_inf D_inf v₀ K₀) (awayHeckeS D_inf v₀ φ_inf K₀ q_star hq))
    (f : IndefQuatFn D_v₀ τ₀ w) :
    indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
        (indefTestFn iso (centerKillAway D_inf v₀ φ_inf K₀ q_star hq 0)
          (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f =
      indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
          (indefTestFn iso (grpConv (K_away_inf D_inf v₀ K₀)
            (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq) (awayHeckeT D_inf v₀ φ_inf K₀ q_star hq))
            (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f -
        (awayHeckeTCosetCard D_inf v₀ φ_inf K₀ q_star hq : ℂ) •
          indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
            (indefTestFn iso (awayHeckeS D_inf v₀ φ_inf K₀ q_star hq)
              (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f :=
  indefConvOp_sub_smul D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m) _ _ _ _
    (isQuatTestFn_indefTestFn' iso 𝒪₀ m hTT (isGrpTestFn_grpInd _))
    (isQuatTestFn_indefTestFn' iso 𝒪₀ m hS (isGrpTestFn_grpInd _))
    (fun u ↦ by simp [centerKillAway, indefTestFn]; ring) f

lemma exists_finPlace_notMem (S : Finset (New.FinPlace F)) :
    ∃ q : New.FinPlace F, q ∉ S := by
  let N := ∏ v ∈ S, Ideal.absNorm v.asIdeal
  obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have hnot_top : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := fun htop ↦ by
    have hnu := (Ideal.span_singleton_eq_top.mp htop).map (Algebra.norm ℤ)
    rw [show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) p by simp, Algebra.norm_algebraMap] at hnu
    have hgt := one_lt_pow₀ (by exact_mod_cast hp.one_lt : (1 : ℤ) < p)
      (Module.finrank_pos (R := ℤ) (M := 𝓞 F)).ne'
    rcases Int.isUnit_iff.mp hnu with h | h <;> omega
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) hnot_top
  let q : New.FinPlace F := ⟨M, hM_max.isPrime, fun hb ↦
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (hb ▸ hM_le (Ideal.subset_span rfl)))⟩
  refine ⟨q, fun hqS ↦ ?_⟩
  have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le hM_le
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) p by simp,
    Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hnorm_dvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hnorm_dvd
  have hq_ne1 : Ideal.absNorm q.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hM_max.ne_top
  have hk0 : k ≠ 0 := fun h0 ↦ hq_ne1 (by change Ideal.absNorm M = 1; rw [hk, h0, pow_zero])
  have hp_dvd : p ∣ Ideal.absNorm q.asIdeal := ⟨p ^ (k - 1), by rw [hk, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]⟩
  have hN_pos : 0 < N := Finset.prod_pos fun v _ ↦ Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hp_le : p ≤ N := Nat.le_of_dvd hN_pos (hp_dvd.trans (Finset.dvd_prod_of_mem _ hqS))
  omega

end Lib.HilbertGalois.SJL