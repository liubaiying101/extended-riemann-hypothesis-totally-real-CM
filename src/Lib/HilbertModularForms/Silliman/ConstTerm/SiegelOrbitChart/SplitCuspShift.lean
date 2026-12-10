module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChevalleyUnitCong
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbGamma
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
public import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Principal Congruence Levels, Split-Cusp Shift & Theta Invariance (`SplitCuspShift`)

Proves:
1. `exists_principalLevel_le_conj_yOrbThetaGamma`: every cusp conjugate `g⁻¹ (yOrbThetaGamma) g`
   contains a principal congruence subgroup `principalLevel F (Fin 2) M_cong`.
2. `exists_split_cusp_shift`: for any `p`-unramified cusp `g_q`, `g'_q = g_q * E12 0` preserves
   `IsPUnramCuspMat` & `toCusp P 𝔫`, has `s ∈ 𝓞 F` (`v_𝔭(s) ≥ 0`), and satisfies
   `hΓ_inf_unit_lift` on `Γ = (g'_q)⁻¹ (yOrbThetaGamma M 𝔫 c₀) g'_q`.
3. `etaU_point_eq_of_conj_yOrbThetaGamma` & `slash_rmAugNullCoords_of_conj_yOrbThetaGamma`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section SplitCuspShift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
private lemma gammaPrincipal_mono' (P : PolarizationData F) {𝔪 𝔪' : (Ideal (𝓞 F))⁰}
    (h : 𝔪.1 ≤ 𝔪'.1) (c : NarrowClassGroup F) :
    GammaPrincipal P 𝔪 c ≤ GammaPrincipal P 𝔪' c :=
  inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono (principalLevel_mono F (Fin 2) h)))

omit [NumberField.IsTotallyReal F] in
private lemma gl2Plus_inv_mem {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) : γ⁻¹ ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]
  intro w hw
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀]
  exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw)

private lemma mulAut_conj_cancel {G : Type*} [Group G] (c a b x : G) :
    (MulAut.conj c) (MulAut.conj (c⁻¹ * (a * b)) x) = a * (b * x * b⁻¹) * a⁻¹ := by
  simp only [MulAut.conj_apply]
  group

private lemma conj_cancel_middle {G : Type*} [Group G] (A B C : G) (h : B * C * B⁻¹ = C) :
    (A * B) * C * (A * B)⁻¹ = A * C * A⁻¹ := by
  calc (A * B) * C * (A * B)⁻¹
      = A * (B * C * B⁻¹) * A⁻¹ := by group
    _ = A * C * A⁻¹ := by rw [h]

private lemma conj_mul_middle {G : Type*} [Group G] (P A B C : G) (h : B * C * B⁻¹ = C) :
    (P * A * B) * C * (P * A * B)⁻¹ = MulAut.conj P (A * C * A⁻¹) := by
  rw [conj_cancel_middle (P * A) B C h, MulAut.conj_apply]
  group

private lemma conj_assoc {G : Type*} [Group G] (a b x : G) :
    a * (b * x * b⁻¹) * a⁻¹ = (a * b) * x * (a * b)⁻¹ := by
  group

/-- For any `g ∈ GL2Plus F`, `g⁻¹ (yOrbThetaGamma M 𝔫 c₀) g` contains a principal level `K(M_cong)`. -/
theorem exists_principalLevel_le_conj_yOrbThetaGamma (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    ∃ M_cong : (Ideal (𝓞 F))⁰, ∀ γ ∈ GL2Plus F,
      diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 →
      γ ∈ Subgroup.comap (MulAut.conj g).toMonoidHom (yOrbThetaGamma M 𝔫 c₀) := by
  let M_θ := natIdeal F (yOrbThetaUnifMod_ne_zero M 𝔫)
  have hM_θ0 : M_θ.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M_θ.2
  obtain ⟨M₀, hM₀⟩ := exists_congruence_unit_sq_congr (F := F) M_θ
  obtain ⟨M₁, hM₁_ne, hM₁⟩ := exists_forall_map_conj_principalLevel_le F
    (fun k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦
      ((componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ * diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * g))⁻¹)
    (fun _ ↦ hM_θ0)
  let M_cong : (Ideal (𝓞 F))⁰ := ⟨M₀.1 ⊓ M₁, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have hM₀_ne : M₀.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M₀.2
    have hmul : M₀.1 * M₁ ≤ M₀.1 ⊓ M₁ := Ideal.mul_le_inf
    rw [Ideal.zero_eq_bot] at h0; rw [h0, le_bot_iff] at hmul
    exact (Ideal.mul_eq_bot.mp hmul).elim hM₀_ne hM₁_ne⟩
  refine ⟨M_cong, fun γ hγ_pos hγ_lev ↦ ?_⟩
  obtain ⟨u, hu_det, hu_cong⟩ := det_sub_one_mem_of_principalLevel
    (principalLevel_mono F (Fin 2) inf_le_left hγ_lev)
  have hu_tp : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
    rw [NumberField.mem_totallyPositiveIntegerUnits, ← hu_det]
    exact (mem_GL2Plus_iff.mp hγ_pos)
  obtain ⟨v, hv_sq, hv_cong⟩ := hM₀ ⟨u, hu_tp⟩ hu_cong
  have hγ_M1 : diagEmb γ ∈ principalLevel F (Fin 2) M₁ :=
    principalLevel_mono F (Fin 2) inf_le_right hγ_lev
  have hk_mem (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      orbitElem M 𝔫 c₀ k.1 k.2 * (g * γ * g⁻¹) * (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹ ∈
        GammaPrincipal P M_θ (orbitClass 𝔫 c₀ k.2) := by
    have h_conj := hM₁ k ⟨diagEmb γ, hγ_M1, rfl⟩
    simp only [inv_inv] at h_conj
    refine ⟨mul_mem (mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2)
        (mul_mem (mul_mem hg hγ_pos) (gl2Plus_inv_mem hg)))
        (gl2Plus_inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2)),
      _, h_conj, ?_⟩
    have hlhs := mulAut_conj_cancel (componentRep P (orbitClass 𝔫 c₀ k.2))
      (diagEmb (orbitElem M 𝔫 c₀ k.1 k.2)) (diagEmb g) (diagEmb γ)
    rw [← map_mul (diagEmb (F := F)) (orbitElem M 𝔫 c₀ k.1 k.2) g] at hlhs
    refine hlhs.trans ?_
    rw [← map_inv (diagEmb (F := F)), ← map_inv (diagEmb (F := F)),
      ← map_mul (diagEmb (F := F)), ← map_mul (diagEmb (F := F)),
      ← map_mul (diagEmb (F := F)), ← map_mul (diagEmb (F := F))]
  have hdet_v (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      ((orbitElem M 𝔫 c₀ k.1 k.2 * (g * γ * g⁻¹) *
        (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹).det : F) = (algebraMap (𝓞 F) F v) ^ 2 := by
    have hd : (orbitElem M 𝔫 c₀ k.1 k.2 * (g * γ * g⁻¹) *
        (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹).det = γ.det := by
      have hg_det : (g * γ * g⁻¹).det = γ.det := by
        rw [map_mul, map_mul, map_inv, mul_comm g.det γ.det, mul_assoc, mul_inv_cancel, mul_one]
      rw [map_mul, map_mul, map_inv, hg_det, mul_comm (orbitElem M 𝔫 c₀ k.1 k.2).det γ.det,
        mul_assoc, mul_inv_cancel, mul_one]
    rw [hd, hu_det, show u = v ^ 2 from hv_sq, Units.val_pow_eq_pow_val, map_pow]
  refine ⟨Subgroup.mem_iInf.mpr fun k ↦ ?_, Subgroup.mem_iInf.mpr fun k ↦ ?_⟩
  · exact ⟨gammaPrincipal_mono' P (natIdeal_unif_le_mod M 𝔫 (orbitClass 𝔫 c₀ k.2)).1 _ (hk_mem k),
      v, hdet_v k, (natIdeal_unif_le_mod M 𝔫 (orbitClass 𝔫 c₀ k.2)).1 hv_cong⟩
  · exact mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P (M.e (orbitClass 𝔫 c₀ k.2)) 1
      (M.r (orbitClass 𝔫 c₀ k.2)) (orbitClass 𝔫 c₀ k.2) _
      (gammaPrincipal_mono' P (natIdeal_unif_le_mod M 𝔫 (orbitClass 𝔫 c₀ k.2)).2 _ (hk_mem k))
      (hdet_v k) ((natIdeal_unif_le_mod M 𝔫 (orbitClass 𝔫 c₀ k.2)).2 hv_cong)

/-- **Split-Cusp Shift:** for any `p`-unramified cusp `g_q` of `yOrbUnr`, `s = 0` (`g'_q = g_q * E12 0`)
preserves `IsPUnramCuspMat` & `toCusp P 𝔫`, has `s ∈ 𝓞 F` (`v_𝔭(s) ≥ 0` everywhere), and satisfies
`hΓ_inf_unit_lift` on `Γ = (g'_q)⁻¹ (yOrbThetaGamma M 𝔫 c₀) g'_q` for any `U ≤ unitCongSubgroup M_cong`. -/
theorem exists_split_cusp_shift (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F}
    (hg_pu : IsPUnramCuspMat P p 𝔫 c₀ g_q) :
    ∃ (s : F) (M_cong : (Ideal (𝓞 F))⁰),
      s ∈ Set.range (algebraMap (𝓞 F) F) ∧
      (let g'_q := g_q * E12 s
       IsPUnramCuspMat P p 𝔫 c₀ g'_q ∧
       (∀ 𝒜 : CuspRep F, 𝒜.mat = g_q →
         ∀ hpos : g'_q ∈ GL2Plus F, (⟨g'_q, hpos, 𝒜.cl⟩ : CuspRep F).toCusp P 𝔫 = 𝒜.toCusp P 𝔫) ∧
       ∀ u ∈ unitCongSubgroup (F := F) M_cong, ∃ d : Fˣ,
         Matrix.GeneralLinearGroup.scalar (Fin 2) d *
           diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 ∈
           Subgroup.comap (MulAut.conj g'_q).toMonoidHom (yOrbThetaGamma M 𝔫 c₀)) := by
  let M_θ := natIdeal F (yOrbThetaUnifMod_ne_zero M 𝔫)
  obtain ⟨M_cong, hM_cong⟩ := exists_congruence_unit_sq_congr (F := F) M_θ
  have hE0 : g_q * E12 (0 : F) = g_q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨0, M_cong, ⟨0, map_zero _⟩, ?_, fun 𝒜 h𝒜 hpos ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hE0]; exact hg_pu
  · have hrep : (⟨g_q * E12 (0 : F), hpos, 𝒜.cl⟩ : CuspRep F) = 𝒜 := by
      cases 𝒜; simp only [CuspRep.mk.injEq, hE0]; exact ⟨h𝒜.symm, trivial⟩
    rw [hrep]
  · obtain ⟨v, hv_sq, hv_cong⟩ := hM_cong ⟨u, hu.1⟩ hu.2
    change u = v ^ 2 at hv_sq
    let d : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹
    refine ⟨d, ?_⟩
    have hdiag_eq : Matrix.GeneralLinearGroup.scalar (Fin 2) d *
          diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 =
        diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹) := by
      apply Units.ext; apply Matrix.ext; intro i j
      have hv_inv : algebraMap (𝓞 F) F ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = (algebraMap (𝓞 F) F (v : 𝓞 F))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
      have hvu : ((v⁻¹ : (𝓞 F)ˣ) : F) * ((u : (𝓞 F)ˣ) : F) = ((v : (𝓞 F)ˣ) : F) := by
        rw [hv_sq, Units.val_pow_eq_pow_val, map_pow, sq, ← mul_assoc, ← map_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, map_one, one_mul]
      have hvu' : (((algebraMap (𝓞 F) F) ↑v)⁻¹) * (algebraMap (𝓞 F) F) ↑u = (algebraMap (𝓞 F) F) ↑v := by
        rw [← hv_inv]; exact hvu
      fin_cases i <;> fin_cases j <;>
        simp [d, Matrix.GeneralLinearGroup.scalar, diagGLF, hvu']
    have hγ_pos : Matrix.GeneralLinearGroup.scalar (Fin 2) d *
          diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 ∈ GL2Plus F := by
      rw [hdiag_eq, mem_GL2Plus_iff]; simp [diagGLF]
    have hdv : diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)) ∈ principalLevel F (Fin 2) M_θ.1 := by
      rw [mem_principalLevel_iff]
      have hv_inv_cong : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M_θ.1 := by
        rw [show ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v : 𝓞 F) - 1) by
          rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring]
        exact M_θ.1.mul_mem_left _ hv_cong
      have hint_u (x : (𝓞 F)ˣ) : algebraMap F 𝔸ᶠ[𝓞 F, F] ((x : (𝓞 F)ˣ) : F) ∈
          integralAdeles (𝓞 F) F := by
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        exact (integralAdeles (𝓞 F) F).algebraMap_mem _
      have h_erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have h_erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      have hint : ∀ i j, ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
            (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)) :
            GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
        fun i j ↦ by
          fin_cases i <;> fin_cases j
          · simp [diagEmb, diagGLF]
          · simp [diagEmb, diagGLF, zero_mem]
          · simp [diagEmb, diagGLF, zero_mem]
          · simpa [diagEmb, diagGLF] using hint_u v⁻¹
      have hinv : ∀ i j, ((↑(diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
            (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)))⁻¹ :
            GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
        fun i j ↦ by
          have hdi : (diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
              (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)))⁻¹ =
              diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)
                (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)) := by
            rw [← map_inv (diagEmb (F := F))]
            congr 1; apply Units.ext; apply Matrix.ext; intro r s
            fin_cases r <;> fin_cases s <;>
              simp [diagGLF, Matrix.inv_def, h_erase0, h_erase1]
          rw [hdi]; fin_cases i <;> fin_cases j
          · simpa [diagEmb, diagGLF] using hint_u v⁻¹
          · simp [diagEmb, diagGLF]
          · simp [diagEmb, diagGLF]
          · simp [diagEmb, diagGLF]
      refine ⟨hint, hinv, fun i j ↦ ?_⟩
      have hmem (x : (𝓞 F)ˣ) (hx : (x : 𝓞 F) - 1 ∈ M_θ.1) :
          (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (x : 𝓞 F), (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ - 1 :
            integralAdeles (𝓞 F) F) ∈ completedIdeal F M_θ.1 := by
        have h1 : (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (x : 𝓞 F),
            (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ - 1 : integralAdeles (𝓞 F) F) =
            (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)) ((x : 𝓞 F) - 1) :=
          Subtype.ext (by
            change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (x : 𝓞 F) - 1 =
              algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((x : 𝓞 F) - 1)
            rw [map_sub, map_one])
        rw [h1]; exact algebraMap_mem_completedIdeal (K := F) hx
      fin_cases i <;> fin_cases j
      · simpa [diagEmb, diagGLF, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]] using hmem v hv_cong
      · convert (zero_mem _ : (0 : integralAdeles (𝓞 F) F) ∈ completedIdeal F M_θ.1)
        exact Subtype.ext (by simp [diagEmb, diagGLF])
      · convert (zero_mem _ : (0 : integralAdeles (𝓞 F) F) ∈ completedIdeal F M_θ.1)
        exact Subtype.ext (by simp [diagEmb, diagGLF])
      · simpa [diagEmb, diagGLF, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]] using hmem v⁻¹ hv_inv_cong
    have hdv' := (SetLike.ext_iff.mp (principalLevel_eq_map_ker F (Fin 2) M_θ.1) _).mp hdv
    obtain ⟨w_ker, hw_ker, hw_eq⟩ := hdv'
    have hE0' : E12 (0 : F) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
    have hk_mem (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
        let g'_q := g_q * E12 (0 : F)
        orbitElem M 𝔫 c₀ k.1 k.2 * (g'_q * (Matrix.GeneralLinearGroup.scalar (Fin 2) d *
            diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1) * g'_q⁻¹) *
          (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹ ∈ GammaPrincipal P M_θ (orbitClass 𝔫 c₀ k.2) := by
      rw [hE0', mul_one, hdiag_eq]
      obtain ⟨_, Mk, x₁, x₂, hfac, hMk_int, hMk_det, -, -⟩ :=
        forall_isPUnramCuspMat_orbitElem_mul_of_isPUnramCuspMat M 𝔫 c₀ hg_pu k
      have hMk_top : Mk ∈ principalLevel F (Fin 2) (⊤ : Ideal (𝓞 F)) := by
        rw [mem_principalLevel_iff]
        have hMk_inv : ∀ i j, ((↑Mk⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) ∈ integralAdeles (𝓞 F) F := by
          have hinvD : ((Mk.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
            (mem_integralUnits_iff_val_mem_and_inv_mem.mp (inv_mem hMk_det)).1
          have hMk_inv_eq : (↑Mk⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
              ((Mk.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • !![(Mk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1,
                -(Mk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1;
                -(Mk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
                (Mk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0] := by
            have h1 : (Mk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹ =
                (↑Mk⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
              (Matrix.GeneralLinearGroup.coe_inv Mk).symm
            rw [← h1, Matrix.inv_def]
            change Ring.inverse ((Mk.det : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
              (Mk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate = _
            rw [Ring.inverse_unit, Matrix.adjugate_fin_two]
          intro i j; fin_cases i <;> fin_cases j
          · rw [hMk_inv_eq]; simpa using mul_mem hinvD (hMk_int 1 1)
          · rw [hMk_inv_eq]; simpa using mul_mem hinvD (neg_mem (hMk_int 0 1))
          · rw [hMk_inv_eq]; simpa using mul_mem hinvD (neg_mem (hMk_int 1 0))
          · rw [hMk_inv_eq]; simpa using mul_mem hinvD (hMk_int 0 0)
        exact ⟨hMk_int, hMk_inv, fun i j ↦ by simp [completedIdeal_top]⟩
      rw [principalLevel_top] at hMk_top
      obtain ⟨Uk, rfl⟩ := hMk_top
      let D₀ := diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)
      have hcomm : diagGL x₁ x₂ * diagEmb D₀ * (diagGL x₁ x₂)⁻¹ = diagEmb D₀ :=
        mul_inv_eq_iff_eq_mul.mpr (by
          apply Units.ext; apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;> simp [D₀, diagGL, diagEmb, diagGLF, mul_comm])
      refine ⟨gl2Plus_conj_iff.mpr (gl2Plus_conj_iff.mpr (hdiag_eq ▸ hγ_pos)),
        integralGL F (Fin 2) (Uk * w_ker * Uk⁻¹), ?_, ?_⟩
      · exact (SetLike.ext_iff.mp (principalLevel_eq_map_ker F (Fin 2) M_θ.1) _).mpr
          (Subgroup.mem_map_of_mem _ ((MonoidHom.normal_ker _).conj_mem w_ker hw_ker Uk))
      · have hconj : diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (g_q * D₀ * g_q⁻¹) *
            (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹) =
            diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * g_q) * diagEmb D₀ *
              (diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * g_q))⁻¹ := by
          simp only [map_mul, map_inv]
          exact conj_assoc _ _ _
        have hres : (componentRep P (orbitClass 𝔫 c₀ k.2) * integralGL F (Fin 2) Uk * diagGL x₁ x₂) *
              diagEmb D₀ *
              (componentRep P (orbitClass 𝔫 c₀ k.2) * integralGL F (Fin 2) Uk * diagGL x₁ x₂)⁻¹ =
            (MulAut.conj (componentRep P (orbitClass 𝔫 c₀ k.2)))
              (integralGL F (Fin 2) Uk * diagEmb D₀ * (integralGL F (Fin 2) Uk)⁻¹) :=
          conj_mul_middle _ _ _ _ hcomm
        change (integralGL F (Fin 2)) w_ker = diagEmb D₀ at hw_eq
        change (MulEquiv.toMonoidHom (MulAut.conj (componentRep P (orbitClass 𝔫 c₀ k.2))))
            (integralGL F (Fin 2) (Uk * w_ker * Uk⁻¹)) =
          diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (g_q * D₀ * g_q⁻¹) * (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹)
        rw [map_mul (integralGL F (Fin 2)), map_mul (integralGL F (Fin 2)),
          map_inv (integralGL F (Fin 2)), hw_eq]
        exact (hconj.trans (hfac ▸ hres)).symm
    have hdet1 (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
        ((orbitElem M 𝔫 c₀ k.1 k.2 * ((g_q * E12 (0 : F)) *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) d *
              diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1) *
            (g_q * E12 (0 : F))⁻¹) *
          (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹).det : F) = 1 := by
      rw [hE0', mul_one, hdiag_eq]
      simp [diagGLF]
    refine ⟨Subgroup.mem_iInf.mpr fun k ↦ ?_, Subgroup.mem_iInf.mpr fun k ↦ ?_⟩
    · refine ⟨gammaPrincipal_mono' P (natIdeal_unif_le_mod M 𝔫 (orbitClass 𝔫 c₀ k.2)).1 _ (hk_mem k),
        1, ?_, by simp⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hdet1 k]; simp
    · refine mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P (M.e (orbitClass 𝔫 c₀ k.2)) 1
        (M.r (orbitClass 𝔫 c₀ k.2)) (orbitClass 𝔫 c₀ k.2) _
        (gammaPrincipal_mono' P (natIdeal_unif_le_mod M 𝔫 (orbitClass 𝔫 c₀ k.2)).2 _ (hk_mem k))
        (v := 1) ?_ (by simp)
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hdet1 k]; simp

/-- For `Γ ≤ g_q⁻¹ (yOrbThetaGamma M 𝔫 c₀) g_q`, every `γ ∈ Γ` preserves `C0_aug.point` and `X.ηU`
at `(orbitElem k * g_q) • τ`. -/
theorem etaU_point_eq_of_conj_yOrbThetaGamma (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F}
    {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ : Γ ≤ Subgroup.comap (MulAut.conj g_q).toMonoidHom (yOrbThetaGamma M 𝔫 c₀))
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let h_k := orbitElem M 𝔫 c₀ k.1 k.2 * g_q
    (M.X c_k).ηU (h_k • (γ • τ)) = (M.X c_k).ηU (h_k • τ) ∧
    (M.C0_aug c_k).point (h_k • (γ • τ)) = (M.C0_aug c_k).point (h_k • τ) := by
  intro c_k h_k
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let β : GL (Fin 2) F := h_k * γ * h_k⁻¹
  have hβ : β ∈ orbitPrincipalSubgroup M 𝔫 c_k := by
    simpa [β, h_k, MulAut.conj_apply, mul_assoc] using
      conj_orbitElem_mem_orbitPrincipal_of_mem M 𝔫 c₀ (hΓ hγ) k
  have hsm : h_k • (γ • τ) = β • (h_k • τ) := by
    rw [← gl2_mul_smul, ← gl2_mul_smul]; congr 1; dsimp only [β]; group
  rw [hsm]
  have hinv := rm_moebius_invariance_of_mem_rmPrincipalUnitCong P (M.he c_k) odd_one (M.hr c_k)
    (M.hr3 c_k) (M.hpad c_k) (M.i c_k) 𝔫 (M.isUnit_card_base c_k) (M.X c_k) hβ (h_k • τ)
  refine ⟨hinv.1, CategoryTheory.Over.OverMorphism.ext ?_⟩
  rw [← rmAugNullMapToC0_comp_ηU (M.X c_k) (M.C0_aug c_k) (β • (h_k • τ)),
    ← rmAugNullMapToC0_comp_ηU (M.X c_k) (M.C0_aug c_k) (h_k • τ), hinv.1]

/-- For `Γ ≤ g_q⁻¹ (yOrbThetaGamma M 𝔫 c₀) g_q`, the `h_k`-slashed coordinate `rmAugNullCoords`
is weight-`(2 * 2^g)` `Γ`-invariant on `ℍ^F`. -/
theorem slash_rmAugNullCoords_of_conj_yOrbThetaGamma (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ : Γ ≤ Subgroup.comap (MulAut.conj g_q).toMonoidHom (yOrbThetaGamma M 𝔫 c₀))
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (t : RMLevelIndex (P.t (orbitClass 𝔫 c₀ k.2)) (M.e (orbitClass 𝔫 c₀ k.2))
      (M.r (orbitClass 𝔫 c₀ k.2) * M.r (orbitClass 𝔫 c₀ k.2) * 1) ⊕ Unit) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let h_k := orbitElem M 𝔫 c₀ k.1 k.2 * g_q
    let w_aug : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
    slash w_aug γ (slash w_aug h_k
      (fun τ ↦ rmAugNullCoords (P.t c_k) (M.e c_k) 1 (M.r c_k) τ t)) =
      slash w_aug h_k (fun τ ↦ rmAugNullCoords (P.t c_k) (M.e c_k) 1 (M.r c_k) τ t) := by
  intro c_k h_k w_aug
  have h_hk_pos : h_k ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) hg_q
  have hγ_pos : γ ∈ GL2Plus F := gl2Plus_conj_iff.mp ((yOrbThetaGamma_le_GL2Plus M 𝔫 c₀) (hΓ hγ))
  let β : GL (Fin 2) F := h_k * γ * h_k⁻¹
  have hβ : β ∈ rmThetaCongSubgroup (P.t c_k) (M.e c_k) 1 (M.r c_k) := by
    simpa [β, h_k, MulAut.conj_apply, mul_assoc] using
      conj_orbitElem_mem_rmThetaCong_of_mem M 𝔫 c₀ (hΓ hγ) k
  have hβ_pos : β ∈ GL2Plus F := gl2Plus_conj_iff.mpr hγ_pos
  rw [← slash_mul w_aug h_hk_pos hγ_pos, show h_k * γ = β * h_k by dsimp only [β]; group,
    slash_mul w_aug hβ_pos h_hk_pos,
    slash_rmAugNullCoords (P.t c_k) (M.he c_k) odd_one (M.hr c_k)
      (by have := M.hr3 c_k; omega) hβ t]

end SplitCuspShift

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
