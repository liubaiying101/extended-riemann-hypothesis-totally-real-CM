module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP09
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section HeckeAlgebraReduction

lemma I_fn_shift_uniformizer_w_eq_v (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m j : ℕ) (g : GL (Fin 2) (New.LocField w)) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let s_w := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w)
    let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer (w.below F))
    I_fn w m (s_w⁻¹ ^ j * g) = I_fn w m ((Matrix.GeneralLinearGroup.map ι s_v)⁻¹ ^ j * g) := by
  intro ι s_w s_v
  let u_val : New.LocField w :=
    (New.uniformizer w : New.LocField w)⁻¹ * ι (New.uniformizer (w.below F))
  have hu_v : Valued.v u_val = 1 := by
    have hv_incl := v_locIncl_inert F hd h2 hσ hwσ hinert
      (New.uniformizer (w.below F) : New.LocField (w.below F))
    dsimp only [u_val]
    rw [map_mul, map_inv₀, New.v_uniformizer, hv_incl, New.v_uniformizer,
      ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
    simp
  have hu_ne : u_val ≠ 0 := fun h0 ↦ by simp [h0] at hu_v
  let u : (New.LocField w)ˣ := Units.mk0 u_val hu_ne
  let k : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ j)
  have hk_mat : k.1 = Matrix.scalar (Fin 2) (u_val ^ j) := by
    dsimp only [k]
    rw [Matrix.GeneralLinearGroup.coe_scalar]
    simp [u]
  have hk : k ∈ New.localIntGL (Fin 2) w := by
    rw [mem_intGL_iff_det_fin2]
    refine ⟨fun a b ↦ ?_, ?_⟩
    · rw [hk_mat]
      fin_cases a <;> fin_cases b <;> simp [Matrix.scalar, hu_v]
    · dsimp only [k]; rw [scalar_GL2_det]
      simp [u, hu_v]
  have heq : s_w⁻¹ ^ j * g = k * ((Matrix.GeneralLinearGroup.map ι s_v)⁻¹ ^ j * g) := by
    rw [← mul_assoc]
    congr 1
    have hs1 : (s_w⁻¹ ^ j : GL (Fin 2) (New.LocField w)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer w)⁻¹ ^ j) := by
      rw [← map_inv, ← map_pow]
    have hs_sv : Matrix.GeneralLinearGroup.map ι s_v =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom (New.uniformizer (w.below F))) := by
      apply Units.ext; refine Matrix.ext fun i' j' ↦ ?_
      change ι (s_v.1 i' j') = (Matrix.scalar (Fin 2) (ι (New.uniformizer (w.below F)))) i' j'
      fin_cases i' <;> fin_cases j' <;> simp [s_v, Matrix.scalar]
    have hs2 : ((Matrix.GeneralLinearGroup.map ι s_v)⁻¹ ^ j : GL (Fin 2) (New.LocField w)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          ((Units.map ι.toMonoidHom (New.uniformizer (w.below F)))⁻¹ ^ j) := by
      rw [hs_sv, ← map_inv, ← map_pow]
    rw [hs1, hs2]
    dsimp only [k]
    rw [← map_mul]
    congr 1
    apply Units.ext
    have h_inv_rw : ((Units.map ι.toMonoidHom (New.uniformizer (w.below F)))⁻¹ : (New.LocField w)ˣ).1 =
        (ι (New.uniformizer (w.below F) : New.LocField (w.below F)))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, Units.coe_map]
      rfl
    rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, h_inv_rw]
    simp only [u, Units.val_mk0, u_val, mul_pow, mul_assoc]
    have h_canc : ι (New.uniformizer (w.below F) : New.LocField (w.below F)) *
        (ι (New.uniformizer (w.below F) : New.LocField (w.below F)))⁻¹ = 1 :=
      mul_inv_cancel₀ ((map_ne_zero ι).mpr (New.uniformizer (w.below F)).ne_zero)
    rw [← mul_pow, h_canc, one_pow, mul_one]
  rw [heq, I_fn_mul_left w m hk]

lemma inert_reduction_to_core (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (h_core : ∀ (m : ℕ) (γ : GL (Fin 2) (New.LocField w))
      (δ : GL (Fin 2) (New.LocField (w.below F))),
      (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
        4 * (δ.det : New.LocField (w.below F)) →
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
        γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ →
      let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      let K_w := New.localIntGL (Fin 2) w
      let K_v := New.localIntGL (Fin 2) (w.below F)
      let Z_γ := twistedCent σ_loc γ
      let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
      Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
      Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) ∧
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        J_fn (w.below F) m (q.out⁻¹ * δ * q.out)))
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (n : ℕ) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ := twistedCent σ_loc γ
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow w K_w (localSphericalHeckeT w) n (q.out⁻¹ * γ * σ_loc q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow (w.below F) K_v (localInertBaseFn (w.below F)) n (q.out⁻¹ * δ * q.out)) := by
  intro σ_loc K_w K_v Z_γ Z_δ
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let ι_GL : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  let s_w := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w)
  have hcomm_ιsv (j : ℕ) (x : GL (Fin 2) (New.LocField w)) :
      (ι_GL s_v)⁻¹ ^ j * x = x * (ι_GL s_v)⁻¹ ^ j := by
    have hs_sv : ι_GL s_v =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom (New.uniformizer v)) := by
      apply Units.ext; refine Matrix.ext fun a b ↦ ?_
      change ι (s_v.1 a b) = (Matrix.scalar (Fin 2) (ι (New.uniformizer v))) a b
      fin_cases a <;> fin_cases b <;> simp [s_v, Matrix.scalar]
    have h1 : (ι_GL s_v)⁻¹ ^ j =
        Matrix.GeneralLinearGroup.scalar (Fin 2) ((Units.map ι.toMonoidHom (New.uniformizer v))⁻¹ ^ j) := by
      rw [hs_sv, ← map_inv, ← map_pow]
    rw [h1, scalar_GL2_mul_comm]
  have hcomm_sv (j : ℕ) (x : GL (Fin 2) (New.LocField v)) :
      s_v⁻¹ ^ (2 * j) * x = x * s_v⁻¹ ^ (2 * j) := by
    have h1 : s_v⁻¹ ^ (2 * j) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ (2 * j)) := by
      rw [← map_inv, ← map_pow]
    rw [h1, scalar_GL2_mul_comm]
  have h_shift_pair (j : ℕ) :
      let γ_j := (ι_GL s_v)⁻¹ ^ j * γ
      let δ_j := s_v⁻¹ ^ (2 * j) * δ
      ((δ_j : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
        4 * (δ_j.det : New.LocField v)) ∧
      (ι_GL δ_j = γ_j * σ_loc γ_j) := by
    intro γ_j δ_j
    let c : New.LocField v := ((New.uniformizer v : New.LocField v)⁻¹) ^ (2 * j)
    have hc : c ≠ 0 := by simp [c]
    have hδ_mat : (δ_j : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
        c • (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)) := by
      refine Matrix.ext fun a b ↦ ?_
      have hs : s_v⁻¹ ^ (2 * j) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ (2 * j)) := by
        rw [← map_inv, ← map_pow]
      change (s_v⁻¹ ^ (2 * j) * δ).1 a b = _
      rw [hs, scalar_GL2_mul_apply]
      simp [c, smul_eq_mul]
    have htr : (δ_j : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace =
        c * (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace := by
      rw [hδ_mat, Matrix.trace_smul, smul_eq_mul]
    have hdet : (δ_j.det : New.LocField v) = c ^ 2 * (δ.det : New.LocField v) := by
      change (δ_j : Matrix (Fin 2) (Fin 2) (New.LocField v)).det = _
      rw [hδ_mat, Matrix.det_smul, Fintype.card_fin]
      rfl
    refine ⟨fun heq ↦ hreg ?_, ?_⟩
    · rw [htr, hdet, mul_pow, show 4 * (c ^ 2 * (δ.det : New.LocField v)) =
          c ^ 2 * (4 * (δ.det : New.LocField v)) by ring] at heq
      exact mul_left_cancel₀ (pow_ne_zero 2 hc) heq
    · have hσ_sv : σ_loc (ι_GL s_v) = ι_GL s_v := by
        apply Units.ext; exact Matrix.ext fun a b ↦ locSigma_comp_locIncl F hwσ (s_v a b)
      calc ι_GL δ_j = ι_GL (s_v⁻¹ ^ (2 * j)) * ι_GL δ := by rw [map_mul]
        _ = (ι_GL s_v)⁻¹ ^ (2 * j) * (γ * σ_loc γ) := by rw [hnorm, map_pow, map_inv]
        _ = ((ι_GL s_v)⁻¹ ^ j * γ) * ((ι_GL s_v)⁻¹ ^ j * σ_loc γ) := by
            have hpow : (ι_GL s_v)⁻¹ ^ (2 * j) = (ι_GL s_v)⁻¹ ^ j * (ι_GL s_v)⁻¹ ^ j := by
              rw [← pow_add, two_mul]
            rw [hpow]
            calc ((ι_GL s_v)⁻¹ ^ j * (ι_GL s_v)⁻¹ ^ j) * (γ * σ_loc γ)
                = ((ι_GL s_v)⁻¹ ^ j * (γ * (ι_GL s_v)⁻¹ ^ j)) * σ_loc γ := by
                    rw [← hcomm_ιsv j γ]; group
              _ = ((ι_GL s_v)⁻¹ ^ j * γ) * ((ι_GL s_v)⁻¹ ^ j * σ_loc γ) := by group
        _ = γ_j * σ_loc γ_j := by
            congr 1
            dsimp only [γ_j]
            rw [map_mul, map_pow, map_inv, hσ_sv]
  have hZγ_shift (j : ℕ) :
      {g | g * ((ι_GL s_v)⁻¹ ^ j * γ) * (σ_loc g)⁻¹ = (ι_GL s_v)⁻¹ ^ j * γ} = (Z_γ : Set _) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Z_γ, twistedCent, Subgroup.mem_mk]
    constructor
    · intro hg
      have hg' : (ι_GL s_v)⁻¹ ^ j * (g * γ * (σ_loc g)⁻¹) = (ι_GL s_v)⁻¹ ^ j * γ := by
        calc (ι_GL s_v)⁻¹ ^ j * (g * γ * (σ_loc g)⁻¹) =
              ((ι_GL s_v)⁻¹ ^ j * g) * γ * (σ_loc g)⁻¹ := by simp only [mul_assoc]
          _ = (g * (ι_GL s_v)⁻¹ ^ j) * γ * (σ_loc g)⁻¹ := by rw [hcomm_ιsv j g]
          _ = g * ((ι_GL s_v)⁻¹ ^ j * γ) * (σ_loc g)⁻¹ := by simp only [mul_assoc]
          _ = (ι_GL s_v)⁻¹ ^ j * γ := hg
      have h := congrArg (((ι_GL s_v)⁻¹ ^ j)⁻¹ * ·) hg'
      change g * γ * (σ_loc g)⁻¹ = γ
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h
    · intro hg
      have hg' : g * γ * (σ_loc g)⁻¹ = γ := hg
      calc g * ((ι_GL s_v)⁻¹ ^ j * γ) * (σ_loc g)⁻¹ =
            (g * (ι_GL s_v)⁻¹ ^ j) * γ * (σ_loc g)⁻¹ := by simp only [mul_assoc]
        _ = ((ι_GL s_v)⁻¹ ^ j * g) * γ * (σ_loc g)⁻¹ := by rw [← hcomm_ιsv j g]
        _ = (ι_GL s_v)⁻¹ ^ j * (g * γ * (σ_loc g)⁻¹) := by simp only [mul_assoc]
        _ = (ι_GL s_v)⁻¹ ^ j * γ := by rw [hg']
  have hZδ_shift (j : ℕ) : Subgroup.centralizer {s_v⁻¹ ^ (2 * j) * δ} = Z_δ := by
    ext g
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, Z_δ]
    constructor
    · intro hg
      have hg' : s_v⁻¹ ^ (2 * j) * (g * δ) = s_v⁻¹ ^ (2 * j) * (δ * g) := by
        calc s_v⁻¹ ^ (2 * j) * (g * δ) = (s_v⁻¹ ^ (2 * j) * g) * δ := by simp only [mul_assoc]
          _ = (g * s_v⁻¹ ^ (2 * j)) * δ := by rw [hcomm_sv j g]
          _ = g * (s_v⁻¹ ^ (2 * j) * δ) := by simp only [mul_assoc]
          _ = (s_v⁻¹ ^ (2 * j) * δ) * g := hg.symm
          _ = s_v⁻¹ ^ (2 * j) * (δ * g) := by simp only [mul_assoc]
      have h := congrArg ((s_v⁻¹ ^ (2 * j))⁻¹ * ·) hg'
      have h' : g * δ = δ * g := by simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h
      exact h'.symm
    · intro hg
      calc (s_v⁻¹ ^ (2 * j) * δ) * g = s_v⁻¹ ^ (2 * j) * (δ * g) := by simp only [mul_assoc]
        _ = s_v⁻¹ ^ (2 * j) * (g * δ) := by rw [hg]
        _ = (s_v⁻¹ ^ (2 * j) * g) * δ := by simp only [mul_assoc]
        _ = (g * s_v⁻¹ ^ (2 * j)) * δ := by rw [hcomm_sv j g]
        _ = g * (s_v⁻¹ ^ (2 * j) * δ) := by simp only [mul_assoc]
  have hZγ_sub (j : ℕ) : twistedCent σ_loc ((ι_GL s_v)⁻¹ ^ j * γ) = Z_γ :=
    SetLike.ext' (hZγ_shift j)
  have h_w_term (j : ℕ) (q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _)) :
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        (inertHeckeCoeff v.q n j * I_fn w (n - 2 * j) (s_w⁻¹ ^ j * (q.out⁻¹ * γ * σ_loc q.out))) =
      inertHeckeCoeff v.q n j *
        (commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        I_fn w (n - 2 * j) (q.out⁻¹ * ((ι_GL s_v)⁻¹ ^ j * γ) * σ_loc q.out)) := by
    rw [I_fn_shift_uniformizer_w_eq_v F hd h2 hσ w hwσ hinert (n - 2 * j) j (q.out⁻¹ * γ * σ_loc q.out)]
    have hcomm : (ι_GL s_v)⁻¹ ^ j * (q.out⁻¹ * γ * σ_loc q.out) =
        q.out⁻¹ * ((ι_GL s_v)⁻¹ ^ j * γ) * σ_loc q.out := by
      calc (ι_GL s_v)⁻¹ ^ j * (q.out⁻¹ * γ * σ_loc q.out)
          = ((ι_GL s_v)⁻¹ ^ j * q.out⁻¹) * γ * σ_loc q.out := by simp only [mul_assoc]
        _ = (q.out⁻¹ * (ι_GL s_v)⁻¹ ^ j) * γ * σ_loc q.out := by rw [hcomm_ιsv j q.out⁻¹]
        _ = q.out⁻¹ * ((ι_GL s_v)⁻¹ ^ j * γ) * σ_loc q.out := by simp only [mul_assoc]
    rw [hcomm]; ring
  have h_v_term (j : ℕ) (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        (inertHeckeCoeff v.q n j * J_fn v (n - 2 * j) (s_v⁻¹ ^ (2 * j) * (q.out⁻¹ * δ * q.out))) =
      inertHeckeCoeff v.q n j *
        (commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        J_fn v (n - 2 * j) (q.out⁻¹ * (s_v⁻¹ ^ (2 * j) * δ) * q.out)) := by
    have hcomm : s_v⁻¹ ^ (2 * j) * (q.out⁻¹ * δ * q.out) =
        q.out⁻¹ * (s_v⁻¹ ^ (2 * j) * δ) * q.out := by
      calc s_v⁻¹ ^ (2 * j) * (q.out⁻¹ * δ * q.out)
          = (s_v⁻¹ ^ (2 * j) * q.out⁻¹) * δ * q.out := by simp only [mul_assoc]
        _ = (q.out⁻¹ * s_v⁻¹ ^ (2 * j)) * δ * q.out := by rw [hcomm_sv j q.out⁻¹]
        _ = q.out⁻¹ * (s_v⁻¹ ^ (2 * j) * δ) * q.out := by simp only [mul_assoc]
    rw [hcomm]; ring
  have h_summ_w (j : ℕ) :
      Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        (inertHeckeCoeff v.q n j * I_fn w (n - 2 * j) (s_w⁻¹ ^ j * (q.out⁻¹ * γ * σ_loc q.out)))) := by
    obtain ⟨hreg_j, hnorm_j⟩ := h_shift_pair j
    have hsumm := (h_core (n - 2 * j) ((ι_GL s_v)⁻¹ ^ j * γ) (s_v⁻¹ ^ (2 * j) * δ) hreg_j hnorm_j).1
    rw [hZγ_sub j] at hsumm
    exact (hsumm.mul_left (inertHeckeCoeff v.q n j)).congr fun q ↦ (h_w_term j q).symm
  have h_summ_v (j : ℕ) :
      Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        (inertHeckeCoeff v.q n j * J_fn v (n - 2 * j) (s_v⁻¹ ^ (2 * j) * (q.out⁻¹ * δ * q.out)))) := by
    obtain ⟨hreg_j, hnorm_j⟩ := h_shift_pair j
    have hsumm := (h_core (n - 2 * j) ((ι_GL s_v)⁻¹ ^ j * γ) (s_v⁻¹ ^ (2 * j) * δ) hreg_j hnorm_j).2.1
    rw [hZδ_shift j] at hsumm
    exact (hsumm.mul_left (inertHeckeCoeff v.q n j)).congr fun q ↦ (h_v_term j q).symm
  have hLHS :
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow w K_w (localSphericalHeckeT w) n (q.out⁻¹ * γ * σ_loc q.out)) =
      ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
          (inertHeckeCoeff v.q n j * I_fn w (n - 2 * j) (s_w⁻¹ ^ j * (q.out⁻¹ * γ * σ_loc q.out))) := by
    refine tsum_congr fun q ↦ ?_
    rw [localConvPow_heckeT_eq w hinert n, Finset.mul_sum]
  have hRHS :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow v K_v (localInertBaseFn v) n (q.out⁻¹ * δ * q.out)) =
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          (inertHeckeCoeff v.q n j * J_fn v (n - 2 * j) (s_v⁻¹ ^ (2 * j) * (q.out⁻¹ * δ * q.out))) := by
    refine tsum_congr fun q ↦ ?_
    rw [localConvPow_inertBaseFn_eq v n, Finset.mul_sum]
  rw [hLHS, hRHS, Summable.tsum_finsetSum (fun j _ ↦ h_summ_w j),
    Summable.tsum_finsetSum (fun j _ ↦ h_summ_v j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hreg_j, hnorm_j⟩ := h_shift_pair j
  have hmatch := (h_core (n - 2 * j) ((ι_GL s_v)⁻¹ ^ j * γ) (s_v⁻¹ ^ (2 * j) * δ) hreg_j hnorm_j).2.2
  rw [hZγ_sub j, hZδ_shift j] at hmatch
  rw [tsum_congr (h_w_term j), tsum_congr (h_v_term j), tsum_mul_left, tsum_mul_left, hmatch]

end HeckeAlgebraReduction

section CoreIdentitySplit

lemma continuous_map_GL2_of_continuous {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] {v₁ : New.FinPlace K₁} {v₂ : New.FinPlace K₂}
    (f : New.LocField v₁ →+* New.LocField v₂) (hf : Continuous f) :
    Continuous (Matrix.GeneralLinearGroup.map f :
      GL (Fin 2) (New.LocField v₁) → GL (Fin 2) (New.LocField v₂)) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact hf.comp ((continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v₁)))))
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact hf.comp ((continuous_apply j).comp ((continuous_apply i).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v₁))).comp continuous_inv)))

lemma isClosed_centralizer_GL2 {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (δ : GL (Fin 2) (New.LocField v)) :
    IsClosed ((Subgroup.centralizer {δ} : Subgroup (GL (Fin 2) (New.LocField v))) : Set (GL (Fin 2) (New.LocField v))) := by
  have heq : ((Subgroup.centralizer {δ} : Subgroup (GL (Fin 2) (New.LocField v))) : Set (GL (Fin 2) (New.LocField v))) =
      (fun g : GL (Fin 2) (New.LocField v) ↦ g * δ * g⁻¹) ⁻¹' {δ} := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      Set.mem_preimage]
    constructor
    · intro hg; rw [← hg]; group
    · intro hg
      calc δ * g = (g * δ * g⁻¹) * g := by rw [hg]
        _ = g * δ := by group
  rw [heq]
  exact isClosed_singleton.preimage ((continuous_id.mul continuous_const).mul continuous_inv)

lemma isClosed_twistedCent_GL2 {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    IsClosed ((twistedCent σ_loc γ : Subgroup (GL (Fin 2) (New.LocField w))) : Set (GL (Fin 2) (New.LocField w))) := by
  intro σ_loc
  have hcont : Continuous σ_loc := continuous_map_GL2_of_continuous _ (New.continuous_locMap _ hwσ)
  have heq : ((twistedCent σ_loc γ : Subgroup (GL (Fin 2) (New.LocField w))) : Set (GL (Fin 2) (New.LocField w))) =
      (fun g : GL (Fin 2) (New.LocField w) ↦ g * γ * (σ_loc g)⁻¹) ⁻¹' {γ} := by
    ext g; rfl
  rw [heq]
  exact isClosed_singleton.preimage
    ((continuous_id.mul continuous_const).mul (continuous_inv.comp hcont))

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
