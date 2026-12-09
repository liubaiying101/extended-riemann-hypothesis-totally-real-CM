module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLatFG
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.RingTheory.PiTensorProduct

/-!
# Deep Congruence Subgroups `N ◁ K_Y` & Adelic Torsion Comparison

Proves:
1. `carayolDeepTorsionAdele_surj`, `carayolDeepPermHom` & `carayolDeepSubgroup`: for any `M > 0`,
   the right-permutation action `K_Y →* Equiv.Perm T_M` and its normal finite-index kernel `N ◁ K_Y`.
2. `carayolDeepSubgroup_conj_mem`: for sufficiently divisible `M`, `(γ₀ i)⁻¹ * m * γ₀ i ∈ K_Y`
   for every `m ∈ N` and every `i` in a finite tuple `γ₀`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Submodule
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section DeepCongruence

variable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
  (Q : Finset ℕ) (b : ℕ → ℤ)

lemma carayolDeepTorsionAdele_surj {M : ℕ} (hM : 0 < M)
    {u : carayolAdelicAlg D (cmCompositum F d)}
    (hu : (M : ℕ) • u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    ∃! t : carayolDeepTorsionQuot 𝒪 d α Q b M,
      u - carayolDeepTorsionAdele 𝒪 d α Q b M t ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1).1
  have _ : ContinuousAdd (carayolAdelicAlg D E) := quat_continuousAdd
  let Mℳ : Set (carayolAdelicAlg D E) := (fun z : carayolAdelicAlg D E ↦ ((M : ℚ)⁻¹ : E) • z) ⁻¹' (ℳ : Set _)
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have he : Continuous e := continuous_induced_dom
  have hM_open : IsOpen Mℳ := hℳ_open.preimage (by
    refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
    have hcomp : (fun z : carayolAdelicAlg D E ↦ e (((M : ℚ)⁻¹ : E) • z) i) =
        fun z ↦ algebraMap E (New.𝔸f E) ((M : ℚ)⁻¹ : E) * e z i := by
      funext z; rcases z with ⟨_, _, _, _⟩; fin_cases i <;> rfl
    rw [show (fun z : carayolAdelicAlg D E ↦ (e ∘ fun w ↦ ((M : ℚ)⁻¹ : E) • w) z i) = _ from hcomp]
    exact continuous_const.mul ((continuous_apply i).comp he))
  have hU_open : IsOpen ((fun z ↦ z - (M : ℕ) • u) ⁻¹' Mℳ) := by
    have hsub_eq : (fun z : carayolAdelicAlg D E ↦ z - (M : ℕ) • u) = fun z ↦ z + -((M : ℕ) • u) :=
      funext fun z ↦ sub_eq_add_neg z _
    rw [hsub_eq]
    exact hM_open.preimage (continuous_id.add continuous_const)
  have hU_ne : ((M : ℕ) • u) ∈ (fun z ↦ z - (M : ℕ) • u) ⁻¹' Mℳ := by
    simp [Mℳ, ℳ.zero_mem]
  obtain ⟨y, hy_mem⟩ := (denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := E) 1).exists_mem_open
    hU_open ⟨(M : ℕ) • u, hU_ne⟩
  let m_d : carayolAdelicAlg D E := ((M : ℚ)⁻¹ : E) • (carayolDiagEmbE D E y * (1 : carayolAdelicUnits D E).val - (M : ℕ) • u)
  have hm_d : m_d ∈ ℳ := hy_mem
  have hdiff : (M : ℕ) • m_d = carayolDiagEmbE D E y * (1 : carayolAdelicUnits D E).val - (M : ℕ) • u :=
    nsmul_inv_adelic hM _
  have hy_lat : y ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1 := by
    change carayolDiagEmbE D E y * (1 : carayolAdelicUnits D E).val ∈ ℳ
    have heq : carayolDiagEmbE D E y * (1 : carayolAdelicUnits D E).val =
        (M : ℕ) • m_d + (M : ℕ) • u :=
      eq_add_of_sub_eq hdiff.symm
    rw [heq]; exact ℳ.add_mem (ℳ.nsmul_mem hm_d M) hu
  let t₀ : carayolDeepTorsionQuot 𝒪 d α Q b M := Submodule.Quotient.mk ⟨y, hy_lat⟩
  have hrel (t : carayolDeepTorsionQuot 𝒪 d α Q b M) (z : carayolSelfDualFrameLat 𝒪 d α Q b 1)
      (ht : t = Submodule.Quotient.mk z) :
      carayolDeepTorsionAdele 𝒪 d α Q b M t - ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E z.1 ∈ ℳ := by
    have hq : t.out - z ∈ LinearMap.range ((M : ℤ) • (LinearMap.id :
        carayolSelfDualFrameLat 𝒪 d α Q b 1 →ₗ[ℤ] carayolSelfDualFrameLat 𝒪 d α Q b 1)) :=
      (Submodule.Quotient.eq _).mp ((Submodule.Quotient.mk_out t).trans ht)
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hq
    have hw_val : t.out.1 - z.1 = (M : ℕ) • w.1 := by
      simpa [Nat.cast_smul_eq_nsmul] using congrArg Subtype.val hw.symm
    have hsub : carayolDeepTorsionAdele 𝒪 d α Q b M t - ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E z.1 =
        carayolDiagEmbE D E w.1 := by
      dsimp only [carayolDeepTorsionAdele]
      rw [← smul_sub, ← map_sub, hw_val, map_nsmul, inv_nsmul_adelic hM]
    rw [hsub]
    have hw2 : carayolDiagEmbE D E w.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := w.2
    simpa using hw2
  have hu_t₀ : u - carayolDeepTorsionAdele 𝒪 d α Q b M t₀ ∈ ℳ := by
    have h1 : u - ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E y = -m_d := by
      have hscale := congrArg (((M : ℚ)⁻¹ : E) • ·) hdiff
      rw [inv_nsmul_adelic hM, smul_sub, inv_nsmul_adelic hM, Units.val_one, mul_one] at hscale
      exact neg_inj.mp (by rw [neg_neg, neg_sub]; exact hscale.symm)
    have h2 := hrel t₀ ⟨y, hy_lat⟩ rfl
    have heq : u - carayolDeepTorsionAdele 𝒪 d α Q b M t₀ =
        (u - ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E y) -
        (carayolDeepTorsionAdele 𝒪 d α Q b M t₀ - ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E y) := by abel
    rw [heq, h1]; exact ℳ.sub_mem (ℳ.neg_mem hm_d) h2
  refine ⟨t₀, hu_t₀, fun t ht ↦ ?_⟩
  have hsub : carayolDeepTorsionAdele 𝒪 d α Q b M t - carayolDeepTorsionAdele 𝒪 d α Q b M t₀ ∈ ℳ := by
    have heq : carayolDeepTorsionAdele 𝒪 d α Q b M t - carayolDeepTorsionAdele 𝒪 d α Q b M t₀ =
        (u - carayolDeepTorsionAdele 𝒪 d α Q b M t₀) - (u - carayolDeepTorsionAdele 𝒪 d α Q b M t) := by abel
    rw [heq]; exact ℳ.sub_mem hu_t₀ ht
  have hsub' : ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E (t.out.1 - t₀.out.1) ∈ ℳ := by
    simpa [carayolDeepTorsionAdele, smul_sub, map_sub] using hsub
  have hw_mem : ((M : ℚ)⁻¹ : E) • (t.out.1 - t₀.out.1) ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1 := by
    change carayolDiagEmbE D E (((M : ℚ)⁻¹ : E) • (t.out.1 - t₀.out.1)) * (1 : carayolAdelicUnits D E).val ∈ ℳ
    rw [Units.val_one, mul_one]
    have hsm : carayolDiagEmbE D E (((M : ℚ)⁻¹ : E) • (t.out.1 - t₀.out.1)) =
        ((M : ℚ)⁻¹ : E) • carayolDiagEmbE D E (t.out.1 - t₀.out.1) := by
      rcases t.out.1 - t₀.out.1 with ⟨r, i, j, k⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        exact (map_mul (algebraMap E (New.𝔸f E)) _ _).trans (Algebra.smul_def _ _).symm
    rwa [hsm]
  rw [← Submodule.Quotient.mk_out t, ← Submodule.Quotient.mk_out t₀, Submodule.Quotient.eq, LinearMap.mem_range]
  refine ⟨⟨((M : ℚ)⁻¹ : E) • (t.out.1 - t₀.out.1), hw_mem⟩, Subtype.ext ?_⟩
  change (M : ℤ) • (((M : ℚ)⁻¹ : E) • (t.out.1 - t₀.out.1)) = t.out.1 - t₀.out.1
  rw [← Int.cast_smul_eq_zsmul E, Int.cast_natCast, smul_smul,
    show (M : E) * ((M : ℚ)⁻¹ : E) = 1 from by
      push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_smul]

/-- Right-multiplication permutation action of `K_Y` on the finite `M`-torsion quotient `T_M`. -/
def carayolDeepPermHom {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M : ℕ} (hM : 0 < M) :
    (carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a) →*
      Equiv.Perm (carayolDeepTorsionQuot 𝒪 d α Q b M) := by
  let K := carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  let E := cmCompositum F d
  have hmul_ℳ (k : K) {u : carayolAdelicAlg D E} (hu : u ∈ ℳ) : u * k.1.val.val ∈ ℳ :=
    (k.2.1.2.1 u hu).1
  have hmul_inv_ℳ (k : K) {u : carayolAdelicAlg D E} (hu : u ∈ ℳ) : u * (k.1⁻¹ : _).val.val ∈ ℳ :=
    hmul_ℳ k⁻¹ hu
  have hstep (k : K) (t : carayolDeepTorsionQuot 𝒪 d α Q b M) :
      ∃! t' : carayolDeepTorsionQuot 𝒪 d α Q b M,
        carayolDeepTorsionAdele 𝒪 d α Q b M t * (k.1⁻¹ : _).val.val -
          carayolDeepTorsionAdele 𝒪 d α Q b M t' ∈ ℳ := by
    refine carayolDeepTorsionAdele_surj 𝒪 d α Q b hM ?_
    rw [← smul_mul_assoc]
    refine hmul_inv_ℳ k ?_
    rw [carayolDeepTorsionAdele, nsmul_inv_adelic hM]
    have ht2 : carayolDiagEmbE D E t.out.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := t.out.2
    simpa using ht2
  let act (k : K) (t : carayolDeepTorsionQuot 𝒪 d α Q b M) : carayolDeepTorsionQuot 𝒪 d α Q b M :=
    (hstep k t).choose
  have hact_spec (k : K) (t : carayolDeepTorsionQuot 𝒪 d α Q b M) :
      carayolDeepTorsionAdele 𝒪 d α Q b M t * (k.1⁻¹ : _).val.val -
        carayolDeepTorsionAdele 𝒪 d α Q b M (act k t) ∈ ℳ := (hstep k t).choose_spec.1
  have hact_uniq (k : K) (t t' : carayolDeepTorsionQuot 𝒪 d α Q b M)
      (h : carayolDeepTorsionAdele 𝒪 d α Q b M t * (k.1⁻¹ : _).val.val -
        carayolDeepTorsionAdele 𝒪 d α Q b M t' ∈ ℳ) : t' = act k t :=
    (hstep k t).choose_spec.2 t' h
  have hact_one (t) : act 1 t = t := (hact_uniq 1 t t (by simp [ℳ.zero_mem])).symm
  have hact_mul (k₁ k₂ : K) (t) : act (k₁ * k₂) t = act k₁ (act k₂ t) := by
    symm; refine hact_uniq (k₁ * k₂) t (act k₁ (act k₂ t)) ?_
    have h1 := hmul_inv_ℳ k₁ (hact_spec k₂ t)
    have h2 := hact_spec k₁ (act k₂ t)
    have hinv : ((k₁ * k₂).1⁻¹ : carayolSimilAdelic D d).val.val =
        (k₂.1⁻¹ : _).val.val * (k₁.1⁻¹ : _).val.val := by simp [mul_inv_rev]
    rw [hinv, ← mul_assoc]
    have heq : carayolDeepTorsionAdele 𝒪 d α Q b M t * (k₂.1⁻¹ : _).val.val * (k₁.1⁻¹ : _).val.val -
        carayolDeepTorsionAdele 𝒪 d α Q b M (act k₁ (act k₂ t)) =
        (carayolDeepTorsionAdele 𝒪 d α Q b M t * (k₂.1⁻¹ : _).val.val -
          carayolDeepTorsionAdele 𝒪 d α Q b M (act k₂ t)) * (k₁.1⁻¹ : _).val.val +
        (carayolDeepTorsionAdele 𝒪 d α Q b M (act k₂ t) * (k₁.1⁻¹ : _).val.val -
          carayolDeepTorsionAdele 𝒪 d α Q b M (act k₁ (act k₂ t))) := by rw [sub_mul]; abel
    rw [heq]; exact ℳ.add_mem h1 h2
  exact
    { toFun := fun k ↦
        { toFun := act k, invFun := act k⁻¹
          left_inv := fun t ↦ by rw [← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun t ↦ by rw [← hact_mul, mul_inv_cancel, hact_one] }
      map_one' := Equiv.ext hact_one
      map_mul' := fun k₁ k₂ ↦ Equiv.ext fun t ↦ hact_mul k₁ k₂ t }

/-- Normal finite-index deep congruence subgroup `N ◁ K_Y` cutting out all `M`-torsion modulo `ℳ`. -/
def carayolDeepSubgroup {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M : ℕ} (hM : 0 < M) :
    Subgroup (carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a) :=
  (carayolDeepPermHom 𝒪 d α Q b hM).ker

instance carayolDeepSubgroup_normal {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M : ℕ} (hM : 0 < M) : (carayolDeepSubgroup 𝒪 d α Q b (N₁ := N₁) (m_b := m_b) (a := a) hM).Normal :=
  MonoidHom.normal_ker _

lemma finite_quot_carayolDeepSubgroup {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M : ℕ} (hM : 0 < M) :
    Finite (carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a ⧸
      carayolDeepSubgroup 𝒪 d α Q b (N₁ := N₁) (m_b := m_b) (a := a) hM) := by
  have _ := finite_carayolDeepTorsionQuot 𝒪 d α Q b hM
  exact Finite.of_injective (QuotientGroup.kerLift (carayolDeepPermHom 𝒪 d α Q b hM))
    (QuotientGroup.kerLift_injective _)

/-- Every element `m ∈ carayolDeepSubgroup` satisfies `x * (m - 1) ∈ M • ℳ` for all `x ∈ ℳ`. -/
lemma carayolDeepSubgroup_sub_one_mem {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M : ℕ} (hM : 0 < M) {m : carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a}
    (hm : m ∈ carayolDeepSubgroup 𝒪 d α Q b hM)
    {x : carayolAdelicAlg D (cmCompositum F d)} (hx : x ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    ∃ y ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, x * (m.1.val.val - 1) = (M : ℕ) • y := by
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have hm_inv : m⁻¹ ∈ carayolDeepSubgroup 𝒪 d α Q b hM := inv_mem hm
  let u := ((M : ℚ)⁻¹ : E) • x
  have hu : (M : ℕ) • u ∈ ℳ := by rwa [nsmul_inv_adelic hM]
  obtain ⟨t, ht, -⟩ := carayolDeepTorsionAdele_surj 𝒪 d α Q b hM hu
  have hfix : carayolDeepTorsionAdele 𝒪 d α Q b M t * m.1.val.val -
      carayolDeepTorsionAdele 𝒪 d α Q b M t ∈ ℳ := by
    have hperm : carayolDeepPermHom 𝒪 d α Q b (N₁ := N₁) (m_b := m_b) (a := a) hM m⁻¹ t = t := by
      rw [MonoidHom.mem_ker.mp hm_inv]; rfl
    have hu_sp : (M : ℕ) • (carayolDeepTorsionAdele 𝒪 d α Q b M t * ((m⁻¹).1⁻¹ : _).val.val) ∈ ℳ := by
      rw [← smul_mul_assoc, show ((m⁻¹).1⁻¹ : carayolSimilAdelic D d) = m.1 from inv_inv m.1]
      refine (m.2.1.2.1 _ ?_).1
      rw [carayolDeepTorsionAdele, nsmul_inv_adelic hM]
      have ht2 : carayolDiagEmbE D E t.out.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := t.out.2
      simpa using ht2
    have hsp := (carayolDeepTorsionAdele_surj 𝒪 d α Q b hM hu_sp).choose_spec.1
    have hch : (carayolDeepTorsionAdele_surj 𝒪 d α Q b hM hu_sp).choose = t := hperm
    simpa [hch] using hsp
  have hmul_m : (u - carayolDeepTorsionAdele 𝒪 d α Q b M t) * m.1.val.val ∈ ℳ := (m.2.1.2.1 _ ht).1
  have hy_mem : u * m.1.val.val - u ∈ ℳ := by
    have heq : u * m.1.val.val - u =
        (u - carayolDeepTorsionAdele 𝒪 d α Q b M t) * m.1.val.val +
        (carayolDeepTorsionAdele 𝒪 d α Q b M t * m.1.val.val - carayolDeepTorsionAdele 𝒪 d α Q b M t) -
        (u - carayolDeepTorsionAdele 𝒪 d α Q b M t) := by rw [sub_mul]; abel
    rw [heq]; exact ℳ.sub_mem (ℳ.add_mem hmul_m hfix) ht
  refine ⟨u * m.1.val.val - u, hy_mem, ?_⟩
  rw [mul_sub, mul_one, smul_sub, ← smul_mul_assoc, nsmul_inv_adelic hM]

/-- For `M = M_γ ^ 2 * M_lev` where `M_γ • γ, M_γ • γ⁻¹ ∈ adelicCarayolOrder` and `M_lev` clears
all base and extra level denominators, `carayolDeepSubgroup M` is conjugated into `K_Y` by `γ`. -/
theorem carayolDeepSubgroup_conj_mem {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M_γ M_lev : ℕ} (hM_γ : 0 < M_γ) (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m_b,
      (M_lev : ℕ) • l ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (γ : carayolSimilAdelic D d)
    (hγ_int : (M_γ : ℕ) • γ.val.val ∈ adelicCarayolOrder 𝒪 d)
    (hγinv_int : (M_γ : ℕ) • (γ⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d)
    {m : carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a}
    (hm : m ∈ carayolDeepSubgroup 𝒪 d α Q b (Nat.mul_pos (Nat.mul_pos hM_γ hM_γ) hM_lev)) :
    γ⁻¹ * m.1 * γ ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a := by
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have hM_pos : 0 < M_γ * M_γ * M_lev := Nat.mul_pos (Nat.mul_pos hM_γ hM_γ) hM_lev
  have hns_inj {n : ℕ} (hn : 0 < n) {u v : carayolAdelicAlg D E} (h : (n : ℕ) • u = (n : ℕ) • v) : u = v := by
    have h1 := congrArg (((n : ℚ)⁻¹ : E) • ·) h
    rwa [inv_nsmul_adelic hn, inv_nsmul_adelic hn] at h1
  have hstep (m₀ : carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a)
      (hm₀ : m₀ ∈ carayolDeepSubgroup 𝒪 d α Q b hM_pos)
      {x : carayolAdelicAlg D E} (hx : x ∈ ℳ) :
      ∃ z ∈ ℳ, x * ((γ⁻¹ * m₀.1 * γ).val.val - 1) = (M_lev : ℕ) • z := by
    have h1 : (M_γ : ℕ) • (x * (γ⁻¹ : _).val.val) ∈ ℳ := by
      rw [← mul_smul_comm]; exact carayolSelfDualAdelicLat_mul_right 𝒪 d α Q b hx hγinv_int
    obtain ⟨y, hy, hy_eq⟩ := carayolDeepSubgroup_sub_one_mem 𝒪 d α Q b hM_pos hm₀ h1
    have hz_mem : (M_γ : ℕ) • (y * γ.val.val) ∈ ℳ := by
      rw [← mul_smul_comm]; exact carayolSelfDualAdelicLat_mul_right 𝒪 d α Q b hy hγ_int
    refine ⟨(M_γ : ℕ) • (y * γ.val.val), hz_mem, ?_⟩
    have hconj : (γ⁻¹ * m₀.1 * γ).val.val - 1 = (γ⁻¹ : _).val.val * (m₀.1.val.val - 1) * γ.val.val := by
      have hval : (γ⁻¹ * m₀.1 * γ).val.val = (γ⁻¹ : _).val.val * m₀.1.val.val * γ.val.val := rfl
      have hgi : (γ⁻¹ : _).val.val * γ.val.val = 1 := by
        rw [← Units.val_mul, show (γ⁻¹ : _).val * γ.val = (γ⁻¹ * γ).val from rfl, inv_mul_cancel]; rfl
      rw [hval, mul_sub, sub_mul, mul_one, hgi]
    have hmid : x * (γ⁻¹ : _).val.val * (m₀.1.val.val - 1) = (M_γ * M_lev) • y := by
      refine hns_inj hM_γ ?_
      rw [← smul_mul_assoc, hy_eq, ← mul_smul]; congr 1; ring
    rw [hconj, ← mul_assoc, ← mul_assoc, hmid, smul_mul_assoc, mul_comm M_γ M_lev, mul_smul]
  have hsc : carayolSimilScaleVal (γ⁻¹ * m.1 * γ) = 1 := by
    have h1 := carayolSimilScaleVal_mul γ⁻¹ γ
    rw [inv_mul_cancel] at h1
    have hone : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
      mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
        (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, m.2.1.1, mul_one, ← h1, hone]
  have hℳ_stab (u : carayolAdelicAlg D E) (hu : u ∈ ℳ) :
      u * (γ⁻¹ * m.1 * γ).val.val ∈ ℳ ∧ u * ((γ⁻¹ * m.1 * γ).val⁻¹ : _).val ∈ ℳ := by
    constructor
    · obtain ⟨z, hz, hzeq⟩ := hstep m hm hu
      have heq : u * (γ⁻¹ * m.1 * γ).val.val = u + (M_lev : ℕ) • z := by
        rw [← hzeq, mul_sub, mul_one, add_sub_cancel]
      rw [heq]; exact ℳ.add_mem hu (ℳ.nsmul_mem hz M_lev)
    · obtain ⟨z, hz, hzeq⟩ := hstep m⁻¹ (inv_mem hm) hu
      have hinv : (γ⁻¹ * m.1 * γ)⁻¹ = γ⁻¹ * (m⁻¹).1 * γ := by
        simp [mul_inv_rev, mul_assoc]
      have heq : u * ((γ⁻¹ * m.1 * γ).val⁻¹ : _).val = u + (M_lev : ℕ) • z := by
        change u * (γ⁻¹ * m.1 * γ)⁻¹.val.val = _
        rw [hinv, ← hzeq, mul_sub, mul_one, add_sub_cancel]
      rw [heq]; exact ℳ.add_mem hu (ℳ.nsmul_mem hz M_lev)
  refine ⟨⟨hsc, hℳ_stab, fun l hl ↦ ?_⟩, fun j ↦ ?_⟩
  · obtain ⟨z, hz, hzeq⟩ := hstep m hm (hlev_base l hl)
    have heq : l * ((γ⁻¹ * m.1 * γ).val.val - 1) = z :=
      hns_inj hM_lev (by rw [← smul_mul_assoc]; exact hzeq)
    rw [mul_sub, mul_one] at heq; rwa [heq]
  · obtain ⟨z, hz, hzeq⟩ := hstep m hm (hlev_extra j)
    have heq : a j * ((γ⁻¹ * m.1 * γ).val.val - 1) = z :=
      hns_inj hM_lev (by rw [← smul_mul_assoc]; exact hzeq)
    rw [mul_sub, mul_one] at heq; rwa [heq]

end DeepCongruence

end Lib.HilbertGalois.Carayol
