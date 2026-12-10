module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Lib.Adelic.Adeles.StrongApproximation
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.Tactic.Lemma

/-!
# Adelic Topology, Compactness & Nondegeneracy on `B(𝔸_f)`

Proves:
1. `carayolAdelicAlg_t2`, `carayolAdelicAlg_continuousSMul`, `carayolAdelicAlg_continuous_mul_left`,
   `carayolAdelicAlg_continuous_mul_right`.
2. `carayolAdelicAlg_eq_of_forall_pairing_eq`: nondegeneracy of `(x, z) ↦ ψf E (quatTrd (x * z))`
   on `B(𝔸_f)`.
3. `isCompact_carayolSelfDualAdelicLat` & `carayolSelfDualAdelicLat_inter_nsmul_eq_zero` &
   `carayolSelfDualAdelicLat_left_mul_order`.
-/

@[expose] public section

noncomputable section

open NumberField Submodule
open scoped NumberField Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

section PairingAndCompactness

variable {D : QuatAlg F} {d : ℕ}

lemma carayolAdelicAlg_t2 : T2Space (carayolAdelicAlg D (cmCompositum F d)) := by
  let E := cmCompositum F d
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  refine ⟨fun x y hxy ↦ ?_⟩
  have he : e x ≠ e y := fun h ↦ hxy (e.injective h)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation he
  exact ⟨e ⁻¹' U, e ⁻¹' V, hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
    hxU, hyV, hUV.preimage e⟩

lemma carayolAdelicAlg_continuousSMul :
    ContinuousSMul (New.𝔸f (cmCompositum F d)) (carayolAdelicAlg D (cmCompositum F d)) := by
  let E := cmCompositum F d
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have he : Continuous e := continuous_induced_dom
  refine ⟨continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)⟩
  have hcomp : (fun p : New.𝔸f E × carayolAdelicAlg D E ↦ e (p.1 • p.2) i) =
      fun p ↦ p.1 * e p.2 i := by
    funext ⟨r, z⟩; fin_cases i <;> rfl
  rw [show (fun p : New.𝔸f E × carayolAdelicAlg D E ↦ (e ∘ fun q ↦ q.1 • q.2) p i) = _ from hcomp]
  exact continuous_fst.mul ((continuous_apply i).comp (he.comp continuous_snd))

lemma carayolAdelicAlg_continuous_mul_left (c : carayolAdelicAlg D (cmCompositum F d)) :
    Continuous (fun z : carayolAdelicAlg D (cmCompositum F d) ↦ c * z) := by
  let E := cmCompositum F d
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have he : Continuous e := continuous_induced_dom
  let eL : carayolAdelicAlg D E ≃ₗ[New.𝔸f E] (Fin 4 → New.𝔸f E) :=
    { toEquiv := e
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }
  let f : (Fin 4 → New.𝔸f E) →ₗ[New.𝔸f E] (Fin 4 → New.𝔸f E) :=
    eL.toLinearMap.comp ((LinearMap.mulLeft (New.𝔸f E) c).comp eL.symm.toLinearMap)
  have hmul : (e ∘ fun z : carayolAdelicAlg D E ↦ c * z) =
      fun p i ↦ e p 0 * f (Pi.single 0 1) i + e p 1 * f (Pi.single 1 1) i +
        e p 2 * f (Pi.single 2 1) i + e p 3 * f (Pi.single 3 1) i := by
    funext p i
    change (e (c * p)) i = _
    have hcp : e (c * p) = f (e p) := by simp [f, eL]
    rw [hcp]
    have hep : e p = ∑ j : Fin 4, e p j • Pi.single j (1 : New.𝔸f E) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hep]
    simp [map_smul, Fin.sum_univ_four, smul_eq_mul, add_assoc]
  refine continuous_induced_rng.mpr ?_
  rw [hmul]
  exact continuous_pi fun i ↦
    (((((continuous_apply 0).comp he).mul continuous_const).add
      (((continuous_apply 1).comp he).mul continuous_const)).add
      (((continuous_apply 2).comp he).mul continuous_const)).add
      (((continuous_apply 3).comp he).mul continuous_const)

lemma carayolAdelicAlg_continuous_mul_right (c : carayolAdelicAlg D (cmCompositum F d)) :
    Continuous (fun z : carayolAdelicAlg D (cmCompositum F d) ↦ z * c) := by
  let E := cmCompositum F d
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have he : Continuous e := continuous_induced_dom
  let eL : carayolAdelicAlg D E ≃ₗ[New.𝔸f E] (Fin 4 → New.𝔸f E) :=
    { toEquiv := e
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }
  let f : (Fin 4 → New.𝔸f E) →ₗ[New.𝔸f E] (Fin 4 → New.𝔸f E) :=
    eL.toLinearMap.comp ((LinearMap.mulRight (New.𝔸f E) c).comp eL.symm.toLinearMap)
  have hmul : (e ∘ fun z : carayolAdelicAlg D E ↦ z * c) =
      fun p i ↦ e p 0 * f (Pi.single 0 1) i + e p 1 * f (Pi.single 1 1) i +
        e p 2 * f (Pi.single 2 1) i + e p 3 * f (Pi.single 3 1) i := by
    funext p i
    change (e (p * c)) i = _
    have hpc : e (p * c) = f (e p) := by simp [f, eL]
    rw [hpc]
    have hep : e p = ∑ j : Fin 4, e p j • Pi.single j (1 : New.𝔸f E) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hep]
    simp [map_smul, Fin.sum_univ_four, smul_eq_mul, add_assoc]
  refine continuous_induced_rng.mpr ?_
  rw [hmul]
  exact continuous_pi fun i ↦
    (((((continuous_apply 0).comp he).mul continuous_const).add
      (((continuous_apply 1).comp he).mul continuous_const)).add
      (((continuous_apply 2).comp he).mul continuous_const)).add
      (((continuous_apply 3).comp he).mul continuous_const)

/-- Nondegeneracy of `(x, z) ↦ ψf E (quatTrd (x * z))` on `B(𝔸_f)`. -/
theorem carayolAdelicAlg_eq_of_forall_pairing_eq
    {z : carayolAdelicAlg D (cmCompositum F d)}
    (hz : ∀ x : carayolAdelicAlg D (cmCompositum F d), New.ψf (cmCompositum F d) (quatTrd (x * z)) = 1) :
    z = 0 := by
  let E := cmCompositum F d
  have h2 : IsUnit (2 : New.𝔸f E) := New.isUnit_natCast_finAdele two_ne_zero
  have ha : IsUnit (algebraMap E (New.𝔸f E) (algebraMap F E D.a)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap F E).injective).mpr D.ha)).map _
  have hb : IsUnit (algebraMap E (New.𝔸f E) (algebraMap F E D.b)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap F E).injective).mpr D.hb)).map _
  have h0 (c : New.𝔸f E) (hc : ∀ t : New.𝔸f E, New.ψf E (t * c) = 1) : c = 0 :=
    New.eq_of_forall_ψf_mul_eq fun t ↦ by simpa using hc t
  have hre : z.re = 0 := h2.mul_left_eq_zero.mp <| h0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨t, 0, 0, 0⟩
  have himI : z.imI = 0 := (h2.mul ha).mul_left_eq_zero.mp <| h0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨0, t, 0, 0⟩
  have himJ : z.imJ = 0 := (h2.mul hb).mul_left_eq_zero.mp <| h0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨0, 0, t, 0⟩
  have himK : z.imK = 0 := ((h2.mul ha).mul hb).neg.mul_left_eq_zero.mp <| h0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨0, 0, 0, t⟩
  exact QuaternionAlgebra.ext hre himI himJ himK

section Compactness

variable [NumberField.IsTotallyReal F] [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]

/-- `carayolSelfDualAdelicLat` is compact in `B(𝔸_f)`. -/
theorem isCompact_carayolSelfDualAdelicLat (𝒪 : D.QuatOrder) (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) :
    IsCompact (carayolSelfDualAdelicLat 𝒪 d α Q b : Set (carayolAdelicAlg D (cmCompositum F d))) := by
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have _ : T2Space (carayolAdelicAlg D E) := carayolAdelicAlg_t2
  have _ : ContinuousAdd (carayolAdelicAlg D E) := quat_continuousAdd
  have _ : ContinuousSMul (New.𝔸f E) (carayolAdelicAlg D E) := carayolAdelicAlg_continuousSMul
  obtain ⟨hℳ_open, _, M₂, _, hM₂_pos, _, hM₂_mem⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1
  have hℳ_closed : IsClosed (ℳ : Set (carayolAdelicAlg D E)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun z ↦ z + (-x)) ⁻¹' ℳ, fun z hz hzx ↦ hx ?_,
      hℳ_open.preimage (continuous_id.add continuous_const), by simp [ℳ.zero_mem]⟩
    have := ℳ.sub_mem hz hzx; simpa [sub_eq_add_neg, add_assoc] using this
  have hsub : ∀ y ∈ ℳ, (M₂ : New.𝔸f E) • y ∈ adelicCarayolOrder 𝒪 d := fun y hy ↦ by
    have hmul_cont : Continuous (fun z : carayolAdelicAlg D E ↦ (M₂ : New.𝔸f E) • z) :=
      continuous_const_smul (M₂ : New.𝔸f E)
    have hcl : IsClosed {z : carayolAdelicAlg D E | (M₂ : New.𝔸f E) • z ∈ adelicCarayolOrder 𝒪 d} :=
      (isCompact_adelicCarayolOrder 𝒪 d).isClosed.preimage hmul_cont
    have hmem_cl : y ∈ closure {z : carayolAdelicAlg D E | z ∈ ℳ ∧ (M₂ : New.𝔸f E) • z ∈ adelicCarayolOrder 𝒪 d} := by
      rw [_root_.mem_closure_iff]
      intro U hU hyU
      obtain ⟨r, hrU, hrℳ⟩ := (denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := E) 1).exists_mem_open
        (hU.inter hℳ_open) ⟨y, hyU, hy⟩
      have hr_lat : r ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1 := by
        change carayolDiagEmbE D E r * (1 : carayolAdelicUnits D E).val ∈ ℳ
        exact hrℳ
      have hr_ord : (M₂ : ℤ) • r ∈ carayolOrder 𝒪 d := hM₂_mem r hr_lat
      refine ⟨carayolDiagEmbE D E r * 1, hrU, hrℳ, ?_⟩
      rw [mul_one, show (M₂ : New.𝔸f E) • carayolDiagEmbE D E r = carayolDiagEmbE D E ((M₂ : ℤ) • r) by
        rcases r with ⟨_, _, _, _⟩; ext <;> simp [carayolDiagEmbE, quatMap, zsmul_eq_mul]]
      intro w; exact Subring.subset_closure (Or.inr ⟨_, hr_ord, rfl⟩)
    have hsub_set : {z : carayolAdelicAlg D E | z ∈ ℳ ∧ (M₂ : New.𝔸f E) • z ∈ adelicCarayolOrder 𝒪 d} ⊆
        {z : carayolAdelicAlg D E | (M₂ : New.𝔸f E) • z ∈ adelicCarayolOrder 𝒪 d} := fun _ h ↦ h.2
    exact closure_minimal hsub_set hcl hmem_cl
  have hM₂_unit : IsUnit (M₂ : New.𝔸f E) := New.isUnit_natCast_finAdele hM₂_pos.ne'
  let invM₂ := (hM₂_unit.unit⁻¹ : (New.𝔸f E)ˣ).val
  have hinv_cont : Continuous (fun z : carayolAdelicAlg D E ↦ invM₂ • z) :=
    continuous_const_smul invM₂
  have hℳ_sub : (ℳ : Set (carayolAdelicAlg D E)) ⊆ (fun z ↦ invM₂ • z) '' (adelicCarayolOrder 𝒪 d : Set _) :=
    fun y hy ↦ ⟨(M₂ : New.𝔸f E) • y, hsub y hy, by
      dsimp only
      rw [smul_smul, show invM₂ * (M₂ : New.𝔸f E) = 1 from by
        change (hM₂_unit.unit⁻¹ * hM₂_unit.unit).val = 1; simp, one_smul]⟩
  exact ((isCompact_adelicCarayolOrder 𝒪 d).image hinv_cont).of_isClosed_subset hℳ_closed hℳ_sub

/-- `⋂_{m > 0} m • ℳ = {0}`. -/
lemma carayolSelfDualAdelicLat_inter_nsmul_eq_zero (𝒪 : D.QuatOrder)
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    {z : carayolAdelicAlg D (cmCompositum F d)}
    (hz : ∀ m : ℕ, 0 < m → ∃ y ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, z = m • y) : z = 0 := by
  let E := cmCompositum F d
  have _ : T2Space (carayolAdelicAlg D E) := carayolAdelicAlg_t2
  have _ : ContinuousSMul (New.𝔸f E) (carayolAdelicAlg D E) := carayolAdelicAlg_continuousSMul
  by_contra hne
  have hU : ({z}ᶜ : Set (carayolAdelicAlg D E)) ∈ nhds 0 :=
    isOpen_compl_singleton.mem_nhds (by simpa using Ne.symm hne)
  obtain ⟨N, hN, hN_mem⟩ := New.exists_natCast_smul_mem_of_isCompact E
    (isCompact_carayolSelfDualAdelicLat 𝒪 α Q b) hU
  obtain ⟨y, hy, hzy⟩ := hz N (Nat.pos_of_ne_zero hN)
  have hneq := hN_mem y hy
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hneq
  exact hneq (by rw [hzy]; rcases y with ⟨_, _, _, _⟩; ext <;> simp [nsmul_eq_mul])

/-- Left stability of `carayolSelfDualAdelicLat` under `carayolOrder 𝒪 d`. -/
lemma carayolSelfDualAdelicLat_left_mul_order (𝒪 : D.QuatOrder)
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val)
    {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {r : carayolAlg D (cmCompositum F d)} (hr : r ∈ carayolOrder 𝒪 d)
    {u : carayolAdelicAlg D (cmCompositum F d)} (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolDiagEmbE D (cmCompositum F d) r * u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have _ : T2Space (carayolAdelicAlg D E) := carayolAdelicAlg_t2
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1).1
  have hℳ_closed : IsClosed (ℳ : Set (carayolAdelicAlg D E)) :=
    (isCompact_carayolSelfDualAdelicLat 𝒪 α Q b).isClosed
  have hcl : IsClosed {z : carayolAdelicAlg D E | carayolDiagEmbE D E r * z ∈ ℳ} :=
    hℳ_closed.preimage (carayolAdelicAlg_continuous_mul_left _)
  have hmem : u ∈ closure {z : carayolAdelicAlg D E | z ∈ ℳ ∧ carayolDiagEmbE D E r * z ∈ ℳ} := by
    rw [_root_.mem_closure_iff]; intro U hU huU
    obtain ⟨y, hyU, hyℳ⟩ := (denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := E) 1).exists_mem_open
      (hU.inter hℳ_open) ⟨u, huU, hu⟩
    refine ⟨carayolDiagEmbE D E y * 1, hyU, hyℳ, ?_⟩
    rw [mul_one, ← map_mul]
    have hy_lat : y ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1 := by
      change carayolDiagEmbE D E y * (1 : carayolAdelicUnits D E).val ∈ ℳ
      exact hyℳ
    have hry := carayolSelfDualFrameLat_left_stable 𝒪 d hα_herm hα_unit 1 hr hy_lat
    change carayolDiagEmbE D E (r * y) * (1 : carayolAdelicUnits D E).val ∈ ℳ at hry
    rwa [Units.val_one, mul_one] at hry
  have hsub_set : {z : carayolAdelicAlg D E | z ∈ ℳ ∧ carayolDiagEmbE D E r * z ∈ ℳ} ⊆
      {z : carayolAdelicAlg D E | carayolDiagEmbE D E r * z ∈ ℳ} := fun _ h ↦ h.2
  exact closure_minimal hsub_set hcl hmem

/-- Fast base-ring `New.𝔸f E`-scalar multiplication by `(m : ℚ)⁻¹` on `carayolAdelicAlg D E`. -/
def carayolQInvSmul {E : Type} [Field E] [NumberField E] [Algebra F E]
    (m : ℕ) (v : carayolAdelicAlg D E) : carayolAdelicAlg D E :=
  (algebraMap E (New.𝔸f E) ((m : ℚ)⁻¹ : E)) • v

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] in
lemma carayolQInvSmul_nsmul {E : Type} [Field E] [NumberField E] [Algebra F E] {M : ℕ} (hM : 0 < M)
    (v : carayolAdelicAlg D E) : carayolQInvSmul M (M • v) = v := by
  have hinv : algebraMap E (New.𝔸f E) ((M : ℚ)⁻¹ : E) * (M : New.𝔸f E) = 1 := by
    rw [← map_natCast (algebraMap E (New.𝔸f E)) M, ← map_mul,
      show ((M : ℚ)⁻¹ : E) * (M : E) = 1 from by push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'),
      map_one]
  dsimp only [carayolQInvSmul]
  rw [← Nat.cast_smul_eq_nsmul (New.𝔸f E) M, smul_smul, hinv, one_smul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] in
lemma nsmul_carayolQInvSmul {E : Type} [Field E] [NumberField E] [Algebra F E] {M : ℕ} (hM : 0 < M)
    (v : carayolAdelicAlg D E) : M • carayolQInvSmul M v = v := by
  have hinv : (M : New.𝔸f E) * algebraMap E (New.𝔸f E) ((M : ℚ)⁻¹ : E) = 1 := by
    rw [← map_natCast (algebraMap E (New.𝔸f E)) M, ← map_mul,
      show (M : E) * ((M : ℚ)⁻¹ : E) = 1 from by push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'),
      map_one]
  dsimp only [carayolQInvSmul]
  rw [← Nat.cast_smul_eq_nsmul (New.𝔸f E) M, smul_smul, hinv, one_smul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] in
lemma carayolQInvSmul_nsmul_comm {E : Type} [Field E] [NumberField E] [Algebra F E]
    (a b : ℕ) (v : carayolAdelicAlg D E) : carayolQInvSmul a (b • v) = b • carayolQInvSmul a v := by
  dsimp only [carayolQInvSmul]
  rw [← Nat.cast_smul_eq_nsmul (New.𝔸f E) b, ← Nat.cast_smul_eq_nsmul (New.𝔸f E) b,
    smul_smul, smul_smul, mul_comm]

lemma carayol_eq_zero_of_forall_mem_ℳ_mul_eq_zero (𝒪 : D.QuatOrder)
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    {w : carayolAdelicAlg D (cmCompositum F d)}
    (hw : ∀ x ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, x * w = 0) : w = 0 := by
  let E := cmCompositum F d
  obtain ⟨_, M₁, _, hM₁_pos, _, hM₁, _⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1
  have h1 : carayolDiagEmbE D E ((M₁ : ℤ) • (1 : carayolAlg D E)) ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
    have hmem := hM₁ 1 (carayolOrder 𝒪 d).one_mem
    change carayolDiagEmbE D E ((M₁ : ℤ) • (1 : carayolAlg D E)) * (1 : carayolAdelicUnits D E).val ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b at hmem
    rwa [Units.val_one, mul_one] at hmem
  have h0 := hw _ h1
  rw [show carayolDiagEmbE D E ((M₁ : ℤ) • (1 : carayolAlg D E)) = (M₁ : ℕ) • (1 : carayolAdelicAlg D E) by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolDiagEmbE, quatMap, zsmul_eq_mul, nsmul_eq_mul],
    smul_mul_assoc, one_mul] at h0
  have h0' := congrArg (carayolQInvSmul M₁) h0
  rwa [carayolQInvSmul_nsmul hM₁_pos, carayolQInvSmul, smul_zero] at h0'

end Compactness

end PairingAndCompactness

end Lib.HilbertGalois.Carayol
