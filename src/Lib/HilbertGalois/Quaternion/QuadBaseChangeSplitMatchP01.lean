module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
  WithZeroTopology
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCS


variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma maxCompactSubgroup_le {G : Type*} [Group G] [TopologicalSpace G] (Z : Subgroup G) :
    maxCompactSubgroup Z ≤ Z :=
  iSup_le fun _ ↦ iSup_le fun hU ↦ iSup_le fun _ ↦ hU

lemma le_maxCompactSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    {U Z : Subgroup G} (hUZ : U ≤ Z) (hUc : IsCompact (U : Set G)) :
    U ≤ maxCompactSubgroup Z :=
  le_iSup_of_le U (le_iSup_of_le hUZ (le_iSup_of_le hUc le_rfl))

lemma maxCompactSubgroup_map_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂]
    (e : G₁ →* G₂) (f : G₂ →* G₁) (he_cont : Continuous e) (hf_cont : Continuous f)
    (Z₁ : Subgroup G₁) (Z₂ : Subgroup G₂)
    (he : ∀ x ∈ Z₁, e x ∈ Z₂ ∧ f (e x) = x) (hf : ∀ y ∈ Z₂, f y ∈ Z₁ ∧ e (f y) = y) :
    (maxCompactSubgroup Z₁).map e = maxCompactSubgroup Z₂ := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    refine iSup_le fun U ↦ iSup_le fun hUZ ↦ iSup_le fun hUc ↦ ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_maxCompactSubgroup (by rintro _ ⟨x, hx, rfl⟩; exact (he x (hUZ hx)).1)
      (hUc.image he_cont)
  · refine iSup_le fun V ↦ iSup_le fun hVZ ↦ iSup_le fun hVc ↦ ?_
    have hVf : V.map f ≤ maxCompactSubgroup Z₁ :=
      le_maxCompactSubgroup (by rintro _ ⟨y, hy, rfl⟩; exact (hf y (hVZ hy)).1)
        (hVc.image hf_cont)
    have hVeq : (V.map f).map e = V := by
      ext y; refine ⟨?_, fun hy ↦ ⟨f y, ⟨y, hy, rfl⟩, (hf y (hVZ hy)).2⟩⟩
      rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [(hf y' (hVZ hy')).2]
    rw [← hVeq]; exact Subgroup.map_mono hVf

lemma subgroup_quotient_card_map {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ →* G₂) (f : G₂ →* G₁) {H₁ K₁ Z₁ : Subgroup G₁}
    (hHK : H₁ ≤ K₁) (hKZ : K₁ ≤ Z₁) (hfe : ∀ x ∈ Z₁, f (e x) = x) :
    Nat.card (K₁ ⧸ H₁.subgroupOf K₁) =
      Nat.card (K₁.map e ⧸ (H₁.map e).subgroupOf (K₁.map e)) := by
  let toQ : K₁ → K₁.map e ⧸ (H₁.map e).subgroupOf (K₁.map e) :=
    fun x ↦ QuotientGroup.mk ⟨e x.1, Subgroup.mem_map_of_mem e x.2⟩
  have htoQ : ∀ x y : K₁, QuotientGroup.leftRel (H₁.subgroupOf K₁) x y → toQ x = toQ y := by
    intro x y hxy; rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hxy
    rw [QuotientGroup.eq]; refine ⟨x.1⁻¹ * y.1, hxy, ?_⟩; simp [map_mul, map_inv]
  let invQ : K₁.map e → K₁ ⧸ H₁.subgroupOf K₁ := fun y ↦
    QuotientGroup.mk ⟨f y.1, by obtain ⟨x, hx, hxy⟩ := y.2; rwa [← hxy, hfe x (hKZ hx)]⟩
  have hinvQ : ∀ x y : K₁.map e,
      QuotientGroup.leftRel ((H₁.map e).subgroupOf (K₁.map e)) x y → invQ x = invQ y := by
    intro x y hxy; rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hxy
    obtain ⟨h, hh, hheq⟩ := hxy; obtain ⟨a, ha, hax⟩ := x.2; obtain ⟨b, hb, hby⟩ := y.2
    rw [QuotientGroup.eq]; change (f x.1)⁻¹ * f y.1 ∈ H₁
    rw [← hax, ← hby, hfe a (hKZ ha), hfe b (hKZ hb)]
    have hmul : e a * e h = e b := by
      have : (e a)⁻¹ * e b = e h := by simpa [← hax, ← hby] using hheq.symm
      rw [← this]; group
    have := congrArg f hmul
    rw [map_mul, hfe a (hKZ ha), hfe h (hKZ (hHK hh)), hfe b (hKZ hb)] at this
    rw [← this, inv_mul_cancel_left]; exact hh
  refine Nat.card_congr
    { toFun := Quotient.lift toQ htoQ, invFun := Quotient.lift invQ hinvQ
      left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        simp only [Quotient.lift_mk, invQ, toQ]; congr 1; exact Subtype.ext (hfe x.1 (hKZ x.2))
      right_inv := fun q ↦ Quotient.inductionOn' q fun y ↦ by
        obtain ⟨x, hx, hxy⟩ := y.2
        simp only [Quotient.lift_mk, toQ, invQ]; congr 1; exact Subtype.ext (by simp [← hxy, hfe x (hKZ hx)]) }

lemma commensIndex_map_of_invOn {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ →* G₂) (f : G₂ →* G₁) {A₁ B₁ Z₁ : Subgroup G₁}
    (hAZ : A₁ ≤ Z₁) (hBZ : B₁ ≤ Z₁) (hfe : ∀ x ∈ Z₁, f (e x) = x) :
    commensIndex A₁ B₁ = commensIndex (A₁.map e) (B₁.map e) := by
  have hinf : (A₁ ⊓ B₁).map e = A₁.map e ⊓ B₁.map e := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx.1, hxy⟩, ⟨x, hx.2, hxy⟩⟩, ?_⟩
    rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have hba : b = a := by have := congrArg f hab; rwa [hfe a (hAZ ha), hfe b (hBZ hb)] at this
    subst hba; exact ⟨b, ⟨ha, hb⟩, rfl⟩
  have h1 := subgroup_quotient_card_map e f (inf_le_left (b := B₁)) hAZ hfe
  have h2 := subgroup_quotient_card_map e f (inf_le_right (a := A₁)) hBZ hfe
  simp only [commensIndex, hinf] at h1 h2 ⊢; rw [h1, h2]

lemma commensIndex_mul_index_of_le {G : Type*} [Group G] {H₂ H₁ A : Subgroup G}
    (h21 : H₂ ≤ H₁) (h1A : H₁ ≤ A) :
    commensIndex A H₂ = commensIndex A H₁ * (Nat.card (H₁ ⧸ H₂.subgroupOf H₁) : ℂ) := by
  have hinf1 : A ⊓ H₁ = H₁ := inf_of_le_right h1A
  have hinf2 : A ⊓ H₂ = H₂ := inf_of_le_right (h21.trans h1A)
  have hmul : Nat.card (A ⧸ H₂.subgroupOf A) =
      Nat.card (A ⧸ H₁.subgroupOf A) * Nat.card (H₁ ⧸ H₂.subgroupOf H₁) := by
    change H₂.relIndex A = H₁.relIndex A * H₂.relIndex H₁; rw [mul_comm]
    exact (Subgroup.relIndex_mul_relIndex H₂ H₁ A h21 h1A).symm
  simp only [commensIndex, hinf1, hinf2, Subgroup.subgroupOf_self,
    show Nat.card (H₁ ⧸ (⊤ : Subgroup H₁)) = 1 from
      Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩,
    show Nat.card (H₂ ⧸ (⊤ : Subgroup H₂)) = 1 from
      Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩,
    Nat.cast_one, div_one, hmul, Nat.cast_mul]

def colMat {k : Type*} (w₁ w₂ : Fin 2 → k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j ↦ if j = 0 then w₁ i else w₂ i

lemma mul_colMat {k : Type*} [CommSemiring k] (A : Matrix (Fin 2) (Fin 2) k) (w₁ w₂ : Fin 2 → k) :
    A * colMat w₁ w₂ = colMat (A *ᵥ w₁) (A *ᵥ w₂) := by
  ext i j; fin_cases j <;> simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]

def testVec {k : Type*} [Zero k] [One k] : Fin 3 → (Fin 2 → k) :=
  ![ ![1, 0], ![0, 1], ![1, 1] ]

lemma mat2_char_mul {k : Type*} [CommRing k] (M : Matrix (Fin 2) (Fin 2) k) {lam₁ : k}
    (h : lam₁ ^ 2 - M.trace * lam₁ + M.det = 0) :
    (M - (M.trace - lam₁) • 1) * (M - lam₁ • 1) = 0 ∧
      (M - lam₁ • 1) * (M - (M.trace - lam₁) • 1) = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two] at h
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
      first | (linear_combination -h) | ring)

lemma colMat_det_pos_exists {k : Type*} [Field k] [NeZero (2 : k)]
    (M : Matrix (Fin 2) (Fin 2) k) (hreg : M.trace ^ 2 ≠ 4 * M.det) :
    ∃ j : Fin 3, (colMat (testVec j) (M *ᵥ testVec j)).det ≠ 0 := by
  by_contra! h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [colMat, testVec, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  have hc10 : M 1 0 = 0 := h0; have hc01 : M 0 1 = 0 := h1
  have hc_diag : M 1 1 = M 0 0 := by linear_combination h2 - h0 + h1
  apply hreg; simp only [Matrix.trace_fin_two, Matrix.det_fin_two, hc10, hc01, hc_diag]; ring

def unitsMkMat {k : Type*} [Field k] (M : Matrix (Fin 2) (Fin 2) k) (hdet : M.det ≠ 0) :
    GL (Fin 2) k :=
  Units.mk M (M.det⁻¹ • M.adjugate)
    (by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul])
    (by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul])

lemma continuous_unitsMkMat {k X : Type*} [Field k] [TopologicalSpace k]
    [IsTopologicalDivisionRing k] [TopologicalSpace X]
    (M : X → Matrix (Fin 2) (Fin 2) k) (hM : Continuous M) (hdet : ∀ x, (M x).det ≠ 0) :
    Continuous fun x ↦ unitsMkMat (M x) (hdet x) := by
  rw [Units.continuous_iff]; refine ⟨hM, ?_⟩
  change Continuous fun x i j ↦ (M x).det⁻¹ * (M x).adjugate i j
  have hce (i j : Fin 2) : Continuous fun x ↦ M x i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  have hci : Continuous fun x ↦ (M x).det⁻¹ := Continuous.inv₀ (by
    simp_rw [Matrix.det_fin_two]; exact ((hce 0 0).mul (hce 1 1)).sub ((hce 0 1).mul (hce 1 0))) hdet
  rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
  fin_cases i <;> fin_cases j <;> dsimp <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg]
  · exact hci.mul (hce 1 1)
  · exact (hci.mul (hce 0 1)).neg
  · exact (hci.mul (hce 1 0)).neg
  · exact hci.mul (hce 0 0)

lemma doubleCoset_finite_of_compact_cover {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Z K_v : Subgroup G) (hK_open : IsOpen (K_v : Set G))
    (P : Set (DoubleCoset.Quotient (Z : Set G) K_v))
    (D : Set G) (hD : IsCompact D)
    (hcov : ∀ q ∈ P, ∃ z ∈ Z, ∃ d ∈ D, q.out = z * d) :
    P.Finite := by
  have : DiscreteTopology (G ⧸ K_v) := QuotientGroup.discreteTopology hK_open
  have hfin : (QuotientGroup.mk '' D : Set (G ⧸ K_v)).Finite :=
    (hD.image QuotientGroup.continuous_mk).finite_of_discrete
  let π_dc : G ⧸ K_v → DoubleCoset.Quotient (Z : Set G) (K_v : Set G) :=
    Quotient.lift (fun g ↦ DoubleCoset.mk Z K_v g) fun g₁ g₂ h ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ K_v := QuotientGroup.eq.mp (Quotient.sound h)
      exact DoubleCoset.eq.mpr ⟨1, Z.one_mem, g₁⁻¹ * g₂, hmem, by group⟩
  refine (hfin.image π_dc).subset fun q hq ↦ ?_
  obtain ⟨z, hz, d, hd, hqd⟩ := hcov q hq
  refine ⟨QuotientGroup.mk d, ⟨d, hd, rfl⟩, ?_⟩
  change DoubleCoset.mk Z K_v d = q
  rw [← DoubleCoset.out_eq' (H := Z) (K := K_v) q, hqd]
  exact (DoubleCoset.eq.mpr ⟨z⁻¹, Z.inv_mem hz, 1, K_v.one_mem, by group⟩).symm

end Lib.HilbertGalois.QBCS
