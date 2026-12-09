module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
public import Lib.HilbertGalois.Carayol.CarayolGPrimeLocalMat
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import TauCeti.Topology.Algebra.Group.Basic

/-!
# Native `G'` Hecke Operators, Compactness, Right-Balancing, and Word Composition

Defines `gPrimeHeckeOp`, `IsHeckeRightBalancedG'`, `isCompact_carayolSimil_of_neat`,
`finite_decompQuotient_gPrime`, `wordSumKernelG'`, and preservation of `IndefGPrimeForms`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Filter Set UpperHalfPlane
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeHeckeOpAndBalance
/-- General Hecke operator `K g K` acting on functions `carayolSimilAdelic D d → V`. -/
def gPrimeHeckeOp {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (g : carayolSimilAdelic D d)
    (K : Subgroup (carayolSimilAdelic D d)) :
    (carayolSimilAdelic D d → V) →ₗ[ℂ] (carayolSimilAdelic D d → V) :=
  ∑ᶠ v : DecompQuotient K K g,
    { toFun f x := f (x * ((v.out : carayolSimilAdelic D d) * g))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Right-`K`-balancing predicate on a `G'` adelic Hecke kernel `(I, a, h)`. -/
def IsHeckeRightBalancedG' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) : Prop :=
  ∀ u ∈ K, ∃ π : Equiv.Perm ι, ∀ i ∈ I,
    π i ∈ I ∧ a (π i) = a i ∧ ∃ k' ∈ K, u * h i = h (π i) * k'

private lemma isHeckeRightBalancedG'_perm_mem {ι : Type*} [DecidableEq ι] {I : Finset ι}
    (π : Equiv.Perm ι) (hmap : ∀ i ∈ I, π i ∈ I) {j : ι} (hj : j ∈ I) : π.symm j ∈ I := by
  have himg : I.image π = I := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap) ?_
    rw [Finset.card_image_of_injective I π.injective]
  obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp (himg.symm ▸ hj)
  simpa [← hyj] using hy

lemma IsHeckeRightBalancedG'.right_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → carayolSimilAdelic D d}
    (hb : IsHeckeRightBalancedG' K I a h) {u : carayolSimilAdelic D d} (hu : u ∈ K)
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x := by
  classical
  obtain ⟨π, hπ⟩ := hb u hu
  unfold gPrimeHeckeWeight
  refine Finset.sum_bij (fun i _ ↦ π i) (fun i hi ↦ (hπ i hi).1)
    (fun _ _ _ _ h12 ↦ π.injective h12)
    (fun j hj ↦ ⟨π.symm j, isHeckeRightBalancedG'_perm_mem π (fun i hi ↦ (hπ i hi).1) hj,
      π.apply_symm_apply j⟩)
    fun i hi ↦ ?_
  obtain ⟨_, ha_eq, k', hk', hmul⟩ := hπ i hi
  have hiff : (x * u) * h i ∈ K ↔ x * h (π i) ∈ K := by
    rw [mul_assoc, hmul, ← mul_assoc]
    exact K.mul_mem_cancel_right hk'
  simp only [hiff, ha_eq]

theorem isHeckeRightBalancedG'_heckeOp (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (g : carayolSimilAdelic D d) [Fintype (DecompQuotient K K g)] :
    IsHeckeRightBalancedG' K Finset.univ (fun _ : DecompQuotient K K g ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) * g) := by
  intro u hu
  let S := (ConjAct.toConjAct g • K).subgroupOf K
  let uk : K := ⟨u, hu⟩
  refine ⟨MulAction.toPerm uk, fun v _ ↦ ⟨Finset.mem_univ _, rfl, ?_⟩⟩
  let w : K ⧸ S := uk • v
  have hrel : w.out⁻¹ * (uk * v.out) ∈ S := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    change w = uk • (v.out : K ⧸ S)
    rw [QuotientGroup.out_eq']
  have hK : g⁻¹ * ((w.out : carayolSimilAdelic D d)⁻¹ * u * (v.out : carayolSimilAdelic D d)) * g ∈ K := by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at hrel
    simpa [uk, mul_assoc] using hrel
  refine ⟨_, hK, by
    change u * ((v.out : carayolSimilAdelic D d) * g) = ((w.out : carayolSimilAdelic D d) * g) * _
    group⟩

theorem isHeckeRightBalancedG'_comp {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂} {a₁ : ι₁ → ℂ} {a₂ : ι₂ → ℂ}
    {h₁ : ι₁ → carayolSimilAdelic D d} {h₂ : ι₂ → carayolSimilAdelic D d}
    (hb₁ : IsHeckeRightBalancedG' K I₁ a₁ h₁) (hb₂ : IsHeckeRightBalancedG' K I₂ a₂ h₂) :
    IsHeckeRightBalancedG' K (I₁ ×ˢ I₂) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ h₁ p.1 * h₂ p.2) := by
  classical
  intro u hu
  obtain ⟨π₁, hπ₁⟩ := hb₁ u hu
  let k₁ : ι₁ → carayolSimilAdelic D d := fun i₁ ↦
    if hi₁ : i₁ ∈ I₁ then (hπ₁ i₁ hi₁).2.2.choose else 1
  have hk₁_mem (i₁ : ι₁) (hi₁ : i₁ ∈ I₁) : k₁ i₁ ∈ K := by
    simpa [k₁, hi₁] using (hπ₁ i₁ hi₁).2.2.choose_spec.1
  have hk₁_eq (i₁ : ι₁) (hi₁ : i₁ ∈ I₁) : u * h₁ i₁ = h₁ (π₁ i₁) * k₁ i₁ := by
    simpa [k₁, hi₁] using (hπ₁ i₁ hi₁).2.2.choose_spec.2
  let π₂ : ι₁ → Equiv.Perm ι₂ := fun i₁ ↦
    if hi₁ : i₁ ∈ I₁ then (hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose else 1
  let π : Equiv.Perm (ι₁ × ι₂) :=
    { toFun := fun p ↦ (π₁ p.1, π₂ p.1 p.2)
      invFun := fun q ↦ (π₁.symm q.1, (π₂ (π₁.symm q.1)).symm q.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine ⟨π, fun ⟨i₁, i₂⟩ hi ↦ ?_⟩
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
  have hπ₂_eq : π₂ i₁ = (hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose := by simp [π₂, hi₁]
  obtain ⟨hi₂', ha₂', k', hk', heq₂⟩ := (hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose_spec i₂ hi₂
  change (π₁ i₁, π₂ i₁ i₂) ∈ I₁ ×ˢ I₂ ∧ a₁ (π₁ i₁) * a₂ (π₂ i₁ i₂) = a₁ i₁ * a₂ i₂ ∧
    ∃ k' ∈ K, u * (h₁ i₁ * h₂ i₂) = h₁ (π₁ i₁) * h₂ (π₂ i₁ i₂) * k'
  rw [hπ₂_eq]
  refine ⟨Finset.mem_product.mpr ⟨(hπ₁ i₁ hi₁).1, hi₂'⟩, by rw [(hπ₁ i₁ hi₁).2.1, ha₂'],
    k', hk', by rw [← mul_assoc, hk₁_eq i₁ hi₁, mul_assoc, heq₂, mul_assoc]⟩

theorem isHeckeRightBalancedG'_sigma {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    {J : Type*} (S : Finset J) (c : J → ℂ) {ι : J → Type*}
    (I : ∀ j, Finset (ι j)) (a : ∀ j, ι j → ℂ) (h : ∀ j, ι j → carayolSimilAdelic D d)
    (hb : ∀ j ∈ S, IsHeckeRightBalancedG' K (I j) (a j) (h j)) :
    IsHeckeRightBalancedG' K (S.sigma I) (fun p : Σ j, ι j ↦ c p.1 * a p.1 p.2)
      (fun p : Σ j, ι j ↦ h p.1 p.2) := by
  classical
  intro u hu
  let πj : ∀ j : J, Equiv.Perm (ι j) := fun j ↦
    if hj : j ∈ S then (hb j hj u hu).choose else 1
  let π : Equiv.Perm (Σ j, ι j) :=
    { toFun := fun p ↦ ⟨p.1, πj p.1 p.2⟩
      invFun := fun q ↦ ⟨q.1, (πj q.1).symm q.2⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine ⟨π, fun ⟨j, i⟩ hij ↦ ?_⟩
  obtain ⟨hj, hi⟩ := Finset.mem_sigma.mp hij
  have hπj_eq : πj j = (hb j hj u hu).choose := by simp [πj, hj]
  obtain ⟨hi', ha', k', hk', heq⟩ := (hb j hj u hu).choose_spec i hi
  change ⟨j, πj j i⟩ ∈ S.sigma I ∧ c j * a j (πj j i) = c j * a j i ∧
    ∃ k' ∈ K, u * h j i = h j (πj j i) * k'
  rw [hπj_eq]
  exact ⟨Finset.mem_sigma.mpr ⟨hj, hi'⟩, by rw [ha'], k', hk', heq⟩

theorem gPrimeHeckeSum_comp (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) {ι₁ ι₂ : Type*}
    (I₁ : Finset ι₁) (I₂ : Finset ι₂) (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ)
    (h₁ : ι₁ → carayolSimilAdelic D d) (h₂ : ι₂ → carayolSimilAdelic D d) :
    (gPrimeHeckeSum D τ₀ d w I₁ a₁ h₁).comp (gPrimeHeckeSum D τ₀ d w I₂ a₂ h₂) =
      gPrimeHeckeSum D τ₀ d w (I₁ ×ˢ I₂) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ h₁ p.1 * h₂ p.2) := by
  ext f z g τ'
  simp only [LinearMap.comp_apply, gPrimeHeckeSum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

theorem gPrimeHeckeSum_sigma (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) {J : Type*} (S : Finset J) (c : J → ℂ)
    {ι : J → Type*} (I : ∀ j, Finset (ι j)) (a : ∀ j, ι j → ℂ)
    (h : ∀ j, ι j → carayolSimilAdelic D d) :
    (∑ j ∈ S, c j • gPrimeHeckeSum D τ₀ d w (I j) (a j) (h j)) =
      gPrimeHeckeSum D τ₀ d w (S.sigma I) (fun p : Σ j, ι j ↦ c p.1 * a p.1 p.2)
        (fun p : Σ j, ι j ↦ h p.1 p.2) := by
  ext f z g τ'
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    gPrimeHeckeSum_apply, smul_eq_mul, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gPrimeHeckeSum_heckeOp (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) (g : carayolSimilAdelic D d)
    (K : Subgroup (carayolSimilAdelic D d)) [Fintype (DecompQuotient K K g)]
    (f : IndefGPrimeFn D τ₀ d w) :
    gPrimeHeckeSum D τ₀ d w Finset.univ (fun _ : DecompQuotient K K g ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) * g) f = fun z ↦ gPrimeHeckeOp g K (f z) := by
  ext z x τ'
  simp only [gPrimeHeckeSum_apply, one_smul, Finset.sum_apply, gPrimeHeckeOp,
    finsum_eq_sum_of_fintype, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply]

theorem gPrimeHeckeSum_mem_indefGPrimeForms (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : QuatWeight F) (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (K : Subgroup (carayolSimilAdelic D d)) {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (hb : IsHeckeRightBalancedG' K I a h)
    {f : IndefGPrimeFn D τ₀ d w} (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K) :
    gPrimeHeckeSum D τ₀ d w I a h f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K := by
  classical
  refine ⟨fun γ d₀ e_γ hγ g z ↦ ?_, fun u hu z g ↦ ?_, fun g idx ↦ ?_⟩
  · dsimp only [indefSlash]
    simp only [gPrimeHeckeSum_apply, Finset.smul_sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm _ (a i), smul_comm (χ (New.principalIdele e_γ) : ℂ) (a i)]
    exact congrArg (a i • ·) (by simpa [indefSlash, mul_assoc] using hf.1 γ d₀ e_γ hγ (g * h i) z)
  · obtain ⟨π, hπ⟩ := hb u hu
    simp_rw [gPrimeHeckeSum_apply]
    refine Finset.sum_bij (fun i _ ↦ π i) (fun i hi ↦ (hπ i hi).1)
      (fun _ _ _ _ h12 ↦ π.injective h12) (fun j hj ↦ ⟨π.symm j,
        isHeckeRightBalancedG'_perm_mem π (fun i hi ↦ (hπ i hi).1) hj, π.apply_symm_apply j⟩)
      fun i hi ↦ ?_
    obtain ⟨_, ha, k', hk', hmul⟩ := hπ i hi
    rw [mul_assoc, hmul, ← mul_assoc, hf.2.1 k' hk', ha]
  · simpa [gPrimeHeckeSum_apply] using
      DifferentiableOn.fun_sum (u := I) fun i _ ↦ (hf.2.2 (g * h i) idx).const_mul (a i)
end GPrimeHeckeOpAndBalance
section CompactnessAndKernels
lemma isCompact_carayolSimil_of_neat (D : QuatAlg F) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) :
    IsCompact (K : Set (carayolSimilAdelic D d)) := by
  let E := cmCompositum F d
  let _ : ContinuousMul (carayolAdelicAlg D E) := ⟨continuous_carayolAdelicAlg_mul D E⟩
  let _ : ContinuousMul (carayolAdelicUnits D E) := inferInstance
  let P_cpt : Set ((New.𝔸f E)ˣ × D.QuatAdelic) :=
    (New.idelesUnitOff (K := E) ∅ : Set (New.𝔸f E)ˣ) ×ˢ (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic)
  have hP_cpt : IsCompact P_cpt := by
    let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
    obtain ⟨⟨M₁, hM₁, hÔ⟩, _⟩ := exists_localOrder_bounds 𝒪
    exact New.isCompact_idelesUnitOff_empty.prod <|
      (isCompact_quatAdelic_box D hM₁ hM₁).of_isClosed_subset
        ((D.adelicOrderUnits 𝒪).isClosed_of_isOpen (isOpen_adelicOrderUnits D 𝒪))
        fun u hu ↦ ⟨hÔ u.val (fun v ↦ (hu v).1),
          hÔ u⁻¹.val (fun v ↦ ((D.adelicOrderUnits 𝒪).inv_mem hu v).1)⟩
  let f_norm : (New.𝔸f E)ˣ × D.QuatAdelic → New.𝔸f E :=
    fun p ↦ p.1.val * star p.1.val * New.finAdeleIncl F E (quatNrd p.2.val)
  have hstar_cont : Continuous (star : New.𝔸f E → New.𝔸f E) :=
    (New.continuous_adeleMap (starRingEnd E)).congr fun x ↦ (New.star_eq_adeleMap x).symm
  have hq_cont (i : Fin 4) : Continuous fun q : D.AdelicRing ↦
      QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b) q i :=
    (continuous_apply i).comp continuous_induced_dom
  have hnrd_cont : Continuous (quatNrd : D.AdelicRing → New.𝔸f F) := by
    have hc : Continuous fun q : D.AdelicRing ↦
        q.re * q.re - algebraMap F (New.𝔸f F) D.a * (q.imI * q.imI) -
          algebraMap F (New.𝔸f F) D.b * (q.imJ * q.imJ) +
          algebraMap F (New.𝔸f F) D.a * algebraMap F (New.𝔸f F) D.b * (q.imK * q.imK) :=
      ((((hq_cont 0).mul (hq_cont 0)).sub (continuous_const.mul ((hq_cont 1).mul (hq_cont 1)))).sub
        (continuous_const.mul ((hq_cont 2).mul (hq_cont 2)))).add
        ((continuous_const.mul continuous_const).mul ((hq_cont 3).mul (hq_cont 3)))
    exact hc.congr fun q ↦ by rcases q with ⟨_, _, _, _⟩; simp [quatNrd]; ring
  have hc1 : Continuous fun p : (New.𝔸f E)ˣ × D.QuatAdelic ↦ p.1.val :=
    Units.continuous_val.comp continuous_fst
  have hf_norm_cont : Continuous f_norm :=
    (hc1.mul (hstar_cont.comp hc1)).mul <| (New.continuous_adeleMap (algebraMap F E)).comp
      (hnrd_cont.comp (Units.continuous_val.comp continuous_snd))
  let Q_cpt : Set (New.𝔸f E) :=
    (fun u : (New.𝔸f ℚ)ˣ ↦ New.finAdeleIncl ℚ E u.val) ''
      (New.idelesUnitOff (K := ℚ) ∅ : Set (New.𝔸f ℚ)ˣ)
  have hQ_cpt : IsCompact Q_cpt := New.isCompact_idelesUnitOff_empty.image
    ((New.continuous_adeleMap (algebraMap ℚ E)).comp Units.continuous_val)
  let Z₁ : Set ((New.𝔸f E)ˣ × D.QuatAdelic) := P_cpt ∩ f_norm ⁻¹' Q_cpt
  have hZ₁_cpt : IsCompact Z₁ := hP_cpt.inter_right (hQ_cpt.isClosed.preimage hf_norm_cont)
  have hcm_cont : Continuous (carayolCMInclAdelic D E) := continuous_induced_rng.mpr <|
    continuous_pi fun i ↦ by fin_cases i; exact continuous_id; all_goals exact continuous_const
  have hqi_cont : Continuous (carayolQuatInclRing D E) := continuous_induced_rng.mpr <|
    continuous_pi fun i ↦ by fin_cases i <;> [exact (New.continuous_adeleMap (algebraMap F E)).comp (hq_cont 0);
      exact (New.continuous_adeleMap (algebraMap F E)).comp (hq_cont 1);
      exact (New.continuous_adeleMap (algebraMap F E)).comp (hq_cont 2);
      exact (New.continuous_adeleMap (algebraMap F E)).comp (hq_cont 3)]
  let ψ : (New.𝔸f E)ˣ × D.QuatAdelic → carayolAdelicUnits D E :=
    fun p ↦ Units.map (carayolCMInclAdelic D E).toMonoidHom p.1 * carayolQuatInclAdelic D E p.2
  have hψ_cont : Continuous ψ :=
    ((Units.continuous_iff.mpr ⟨hcm_cont.comp Units.continuous_val, hcm_cont.comp Units.continuous_coe_inv⟩ :
      Continuous (Units.map (carayolCMInclAdelic D E).toMonoidHom)).comp continuous_fst).mul
    ((Units.continuous_iff.mpr ⟨hqi_cont.comp Units.continuous_val, hqi_cont.comp Units.continuous_coe_inv⟩ :
      Continuous (carayolQuatInclAdelic D E)).comp continuous_snd)
  have hnrd_prod (e : (New.𝔸f E)ˣ) (q : D.QuatAdelic) :
      (ψ (e, q)).val * carayolStarAdelic (ψ (e, q)).val =
        carayolCMInclAdelic D E (f_norm (e, q)) := by
    have hc (a : New.𝔸f E) (x : carayolAdelicAlg D E) :
        x * carayolCMInclAdelic D E a = carayolCMInclAdelic D E a * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic, mul_comm]
    change (carayolCMInclAdelic D E e.val * carayolQuatInclRing D E q.val) *
        carayolStarAdelic (carayolCMInclAdelic D E e.val * carayolQuatInclRing D E q.val) = _
    rw [carayolStarAdelic_mul (cmCompositum_star_algebraMap F d),
      show carayolStarAdelic (carayolCMInclAdelic D E e.val) = carayolCMInclAdelic D E (star e.val) by
        ext <;> simp [carayolCMInclAdelic, carayolStarAdelic],
      carayolStarAdelic_quatIncl (cmCompositum_star_algebraMap F d),
      mul_assoc, ← mul_assoc (carayolQuatInclRing D E q.val), hc]
    change carayolCMInclAdelic D E e.val * (carayolCMInclAdelic D E (star e.val) *
      (carayolQuatInclRing D E q.val * carayolQuatInclRing D E (star q.val))) = _
    have hqst : q.val * star q.val = ⟨quatNrd q.val, 0, 0, 0⟩ := by
      rcases q.val with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring
    have hq_cm : carayolQuatInclRing D E ⟨quatNrd q.val, 0, 0, 0⟩ =
        carayolCMInclAdelic D E (New.finAdeleIncl F E (quatNrd q.val)) := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolQuatInclRing, carayolCMInclAdelic]
    rw [← map_mul (carayolQuatInclRing D E), hqst, hq_cm, ← mul_assoc, ← map_mul, ← map_mul]
  have hZ₁_mem (p : Z₁) : ψ p.1 ∈ carayolSimilAdelic D d := by
    obtain ⟨u_ε, hu_ε, hfn⟩ := p.2.2
    rw [New.idelesUnitOff_empty] at hu_ε
    refine ⟨1, ⟨⟨u_ε.val, hu_ε.1⟩, ⟨u_ε⁻¹.val, hu_ε.2⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩, one_pos, ?_⟩
    rw [hnrd_prod p.1.1 p.1.2, ← hfn]; simp [carayolCMInclAdelic]; rfl
  let ψ' : Z₁ → carayolSimilAdelic D d := fun p ↦ ⟨ψ p.1, hZ₁_mem p⟩
  have hψ'_cont : Continuous ψ' := (hψ_cont.comp continuous_subtypeVal).subtype_mk hZ₁_mem
  have _ : CompactSpace Z₁ := isCompact_iff_compactSpace.mp hZ₁_cpt
  have hW_cpt : IsCompact (ψ' ⁻¹' (K : Set (carayolSimilAdelic D d))) :=
    ((K.isClosed_of_isOpen hKo).preimage hψ'_cont).isCompact
  have himg : ψ' '' (ψ' ⁻¹' (K : Set (carayolSimilAdelic D d))) = (K : Set (carayolSimilAdelic D d)) := by
    refine Set.Subset.antisymm (fun _ ⟨_, hp, hy⟩ ↦ hy ▸ hp) fun k hk ↦ ?_
    obtain ⟨e, q, he, hq, hk_eq⟩ := hNeat.hK_fac k hk
    let ε := k.property.choose_spec.choose
    let u_ε : (New.𝔸f ℚ)ˣ := Units.map (New.Ô ℚ).subtype.toMonoidHom ε
    have hc1 : New.finAdeleIncl ℚ (cmCompositum F d) (algebraMap ℚ (New.𝔸f ℚ) k.property.choose) = 1 :=
      (congrArg (fun c : ℚ ↦ New.finAdeleIncl ℚ (cmCompositum F d) (algebraMap ℚ (New.𝔸f ℚ) c))
        (hNeat.hK_scale k hk)).trans (by simp)
    have hk_norm : k.1.1 * carayolStarAdelic k.1.1 =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E u_ε.val) :=
      k.property.choose_spec.choose_spec.2.trans <| congrArg (carayolCMInclAdelic D E) <| by
        dsimp only [E, u_ε]; rw [map_mul, hc1, one_mul]; rfl
    have hcm_eq : carayolCMInclAdelic D E (New.finAdeleIncl ℚ E u_ε.val) =
        carayolCMInclAdelic D E (f_norm (e, q)) := by
      rw [← hnrd_prod e q, show ψ (e, q) = k.1 from hk_eq.symm]; exact hk_norm.symm
    have hfn : f_norm (e, q) ∈ Q_cpt :=
      ⟨u_ε, (New.idelesUnitOff_empty (K := ℚ)).symm ▸ ⟨ε.1.2, ε⁻¹.1.2⟩,
        congrArg QuaternionAlgebra.re hcm_eq⟩
    have hk'_eq : ψ' ⟨(e, q), ⟨he, hq⟩, hfn⟩ = k := Subtype.ext (hk_eq.symm : ψ (e, q) = k.1)
    exact ⟨⟨(e, q), ⟨he, hq⟩, hfn⟩, by change ψ' _ ∈ K; rw [hk'_eq]; exact hk, hk'_eq⟩
  exact himg ▸ hW_cpt.image hψ'_cont
lemma finite_decompQuotient_gPrime (D : QuatAlg F) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (g : carayolSimilAdelic D d) :
    Finite (DecompQuotient K K g) := by
  let _ : ContinuousMul (carayolAdelicAlg D (cmCompositum F d)) :=
    ⟨continuous_carayolAdelicAlg_mul D (cmCompositum F d)⟩
  have hKcpt := isCompact_carayolSimil_of_neat D 𝒪 d hKo hNeat
  have _ : DiscreteTopology (carayolSimilAdelic D d ⧸ K) := QuotientGroup.discreteTopology hKo
  have hdc : IsCompact (DoubleCoset.doubleCoset g (K : Set (carayolSimilAdelic D d)) K) :=
    (hKcpt.mul isCompact_singleton).mul hKcpt
  let img : Set (carayolSimilAdelic D d ⧸ K) :=
    (QuotientGroup.mk : carayolSimilAdelic D d → carayolSimilAdelic D d ⧸ K) ''
      DoubleCoset.doubleCoset g (K : Set (carayolSimilAdelic D d)) K
  have : Finite img := ((hdc.image QuotientGroup.continuous_mk).finite_of_discrete).to_subtype
  exact Finite.of_injective (fun v : DecompQuotient K K g ↦
      (⟨((v.out : carayolSimilAdelic D d) * g : carayolSimilAdelic D d),
        ⟨(v.out : carayolSimilAdelic D d) * g,
          DoubleCoset.mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, by simp⟩, rfl⟩⟩ : img))
    fun _ _ h ↦ DoubleCoset.mk_out_mul_injective K K g (congrArg Subtype.val h)

def WordIdxG' {σ : Type} (I₀ : σ → Type) : List σ → Type
  | [] => Unit
  | s :: L => I₀ s × WordIdxG' I₀ L
def wordSumKernelG' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d) :
    ∀ L : List σ,
      Finset (WordIdxG' I₀ L) × (WordIdxG' I₀ L → ℂ) × (WordIdxG' I₀ L → carayolSimilAdelic D d)
  | [] => (({()} : Finset Unit), fun _ ↦ 1, fun _ ↦ 1)
  | s :: L =>
    let k := wordSumKernelG' I a h L
    (I s ×ˢ k.1, fun p ↦ a s p.1 * k.2.1 p.2, fun p ↦ h s p.1 * k.2.2 p.2)

lemma wordSumKernelG'_props {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {τ₀ : InfinitePlace F} {K' : Subgroup (carayolSimilAdelic D d)}
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d)
    (hb₀ : ∀ s, IsHeckeRightBalancedG' K' (I s) (a s) (h s))
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hloc₀ : ∀ s, ∀ i ∈ I s, carayolSimilLocalMatrixAt w₁ φ₁ (h s i) = 1)
    (w_base : QuatWeight F) {f₁ f₂ : IndefGPrimeFn D τ₀ d w_base} (eig : σ → ℂ)
    (heig : ∀ s, gPrimeHeckeSum D τ₀ d w_base (I s) (a s) (h s) f₁ = eig s • f₁ ∧
      gPrimeHeckeSum D τ₀ d w_base (I s) (a s) (h s) f₂ = eig s • f₂) (L : List σ) :
    IsHeckeRightBalancedG' K' (wordSumKernelG' I a h L).1 (wordSumKernelG' I a h L).2.1
      (wordSumKernelG' I a h L).2.2 ∧
    (∀ p ∈ (wordSumKernelG' I a h L).1,
      carayolSimilLocalMatrixAt w₁ φ₁ ((wordSumKernelG' I a h L).2.2 p) = 1) ∧
    gPrimeHeckeSum D τ₀ d w_base (wordSumKernelG' I a h L).1 (wordSumKernelG' I a h L).2.1
      (wordSumKernelG' I a h L).2.2 f₁ = (L.map eig).prod • f₁ ∧
    gPrimeHeckeSum D τ₀ d w_base (wordSumKernelG' I a h L).1 (wordSumKernelG' I a h L).2.1
      (wordSumKernelG' I a h L).2.2 f₂ = (L.map eig).prod • f₂ := by
  induction L with
  | nil =>
    refine ⟨fun u hu ↦ ⟨1, fun p _ ↦ ⟨Finset.mem_singleton_self _, rfl, u, hu, by simp [wordSumKernelG']⟩⟩,
      fun p _ ↦ map_one _, ?_, ?_⟩
    all_goals
      ext z g τ'; rw [gPrimeHeckeSum_apply]; dsimp only [WordIdxG', wordSumKernelG']
      rw [Finset.sum_singleton, one_smul, mul_one, List.map_nil, List.prod_nil, one_smul]
  | cons s L ih =>
    refine ⟨isHeckeRightBalancedG'_comp (hb₀ s) ih.1, fun p hp ↦ ?_, ?_, ?_⟩
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      dsimp only [wordSumKernelG']; rw [map_mul, hloc₀ s p.1 hp1, ih.2.1 p.2 hp2, one_mul]
    · dsimp only [WordIdxG', wordSumKernelG']; rw [← gPrimeHeckeSum_comp, LinearMap.comp_apply,
        ih.2.2.1, map_smul, (heig s).1, smul_smul, mul_comm, List.map_cons, List.prod_cons]
    · dsimp only [WordIdxG', wordSumKernelG']; rw [← gPrimeHeckeSum_comp, LinearMap.comp_apply,
        ih.2.2.2, map_smul, (heig s).2, smul_smul, mul_comm, List.map_cons, List.prod_cons]
end CompactnessAndKernels
end Lib.HilbertGalois.Carayol
