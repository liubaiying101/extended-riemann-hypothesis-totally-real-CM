module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalMatch
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local norm and central-scalar-shifted Shintani Fundamental Lemma (inert & ramified)

* `localNormAt`, `locMap_localNormAt`, `localQuadChar_localNormAt`: local norm homomorphism
  `N_{E_w/F_v} : (LocField w)ˣ →* (LocField v)ˣ` at a non-split place `w`.
* `local_twisted_orbital_inert_and_ramified_shift`: shifted version of
  `local_twisted_orbital_inert_and_ramified` under `scalar z_w⁻¹` on `E_w` and
  `scalar (N z_w)⁻¹` on `F_v`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma exists_localNormAt_val {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (z : (New.LocField w)ˣ) :
    ∃ x : (New.LocField (w.below F))ˣ,
      Units.map (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl).toMonoidHom x =
        z * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom z := by
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hfix : σ (z.1 * σ z.1) = z.1 * σ z.1 := by
    rw [map_mul, QBCI.locSigma_involutive F hσ hwσ, mul_comm]
  obtain ⟨x, hx⟩ := (QBCI.fixedPoints_locSigma F hd h2 hσ hwσ _).mp hfix
  have hx_ne : x ≠ 0 := fun h0 ↦ (mul_ne_zero z.ne_zero ((map_ne_zero σ).mpr z.ne_zero))
    (by rw [← hx, h0, map_zero])
  exact ⟨Units.mk0 x hx_ne, Units.ext hx⟩

/-- Local norm homomorphism `N_{E_w/F_v} : (LocField w)ˣ →* (LocField v)ˣ` at a non-split place `w`. -/
def localNormAt {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    (New.LocField w)ˣ →* (New.LocField (w.below F))ˣ where
  toFun z := (exists_localNormAt_val F hd h2 hσ w hwσ z).choose
  map_one' := Units.ext ((New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl).injective (by
    have h := Units.ext_iff.mp (exists_localNormAt_val F hd h2 hσ w hwσ 1).choose_spec
    simpa using h))
  map_mul' z₁ z₂ := Units.ext ((New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl).injective (by
    have h1 := Units.ext_iff.mp (exists_localNormAt_val F hd h2 hσ w hwσ z₁).choose_spec
    have h2' := Units.ext_iff.mp (exists_localNormAt_val F hd h2 hσ w hwσ z₂).choose_spec
    have h12 := Units.ext_iff.mp (exists_localNormAt_val F hd h2 hσ w hwσ (z₁ * z₂)).choose_spec
    change New.locMap (algebraMap F (quadExtField F d)) rfl (exists_localNormAt_val F hd h2 hσ w hwσ (z₁ * z₂)).choose.1 =
      New.locMap (algebraMap F (quadExtField F d)) rfl ((exists_localNormAt_val F hd h2 hσ w hwσ z₁).choose.1 *
        (exists_localNormAt_val F hd h2 hσ w hwσ z₂).choose.1)
    conv_rhs => rw [map_mul]
    calc New.locMap (algebraMap F (quadExtField F d)) rfl
          (exists_localNormAt_val F hd h2 hσ w hwσ (z₁ * z₂)).choose.1
        = (z₁ * z₂ : (New.LocField w)ˣ).1 *
            New.locMap (quadExtGalAut F d).toRingHom hwσ (z₁ * z₂ : (New.LocField w)ˣ).1 := h12
      _ = (z₁.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ z₁.1) *
            (z₂.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ z₂.1) := by
          simp only [Units.val_mul, map_mul]; ring
      _ = _ := congrArg₂ (· * ·) h1.symm h2'.symm))

lemma locMap_localNormAt {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (z : (New.LocField w)ˣ) :
    Units.map (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl).toMonoidHom
        (localNormAt F hd h2 hσ w hwσ z) =
      z * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom z :=
  (exists_localNormAt_val F hd h2 hσ w hwσ z).choose_spec

lemma localQuadChar_localNormAt {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (z : (New.LocField w)ˣ) :
    localQuadChar F d w hwσ (localNormAt F hd h2 hσ w hwσ z) = 1 := by
  simp only [localQuadChar]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, locMap_localNormAt F hd h2 hσ w hwσ z⟩ h

lemma scalar_comm_gl2_factor {K : Type*} [Field K] (a : Kˣ) (g : GL (Fin 2) K) :
    g * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a * g :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Shifted Haar-weighted Shintani Fundamental Lemma at inert and ramified places with an
arbitrary central-scalar translate `z_w ∈ (LocField w)ˣ` and `N(z_w) ∈ (LocField v)ˣ`. -/
theorem local_twisted_orbital_inert_and_ramified_shift (d : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (n : ℕ) (z_w : (New.LocField w)ˣ) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) v
    let s_w := Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹
    let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          rw [map_mul, mul_inv_rev]; calc a * b * γ * ((σ_loc b)⁻¹ * (σ_loc a)⁻¹)
              = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          rw [map_inv, inv_inv]; calc a⁻¹ * γ * σ_loc a = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [ha]
            _ = γ := by group }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    let TO (φ : GL (Fin 2) (New.LocField w) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ * σ_loc q.out)
    let O (φ : GL (Fin 2) (New.LocField v) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * δ * q.out)
    (w.q = v.q ^ 2 →
      TO (fun g ↦ localConvPow w K_w (localSphericalHeckeT w) n (s_w * g)) =
        O (fun g ↦ localConvPow v K_v (localInertBaseFn v) n (s_v * g))) ∧
    (w.asIdeal.ramificationIdx (𝓞 F) = 2 →
      TO (fun g ↦ localConvPow w K_w (localSphericalHeckeT w) n (s_w * g)) =
        O (localKAvg v (localRamBaseSubgroup v)
          (fun g ↦ localRamHeckeTPow F d w hwσ n (s_v * g)))) := by
  intro v σ_loc K_w K_v s_w s_v Z_γ Z_δ TO O
  let c_v : (New.LocField v)ˣ := (localNormAt F hd h2 hσ w hwσ z_w)⁻¹
  let γ' := s_w * γ
  let δ' := s_v * δ
  have hreg' : δ'.1.trace ^ 2 ≠ 4 * (δ'.det : New.LocField v) := by
    have htr : δ'.1.trace = (c_v : New.LocField v) * δ.1.trace := by
      have hs : s_v.1 = Matrix.scalar (Fin 2) (c_v : New.LocField v) := rfl
      change (s_v.1 * δ.1).trace = _; rw [hs, Matrix.trace_fin_two]; simp [Matrix.trace_fin_two]; ring
    have hdet : (δ'.det : New.LocField v) = (c_v : New.LocField v) ^ 2 * (δ.det : New.LocField v) := by
      dsimp only [δ']; rw [map_mul, Units.val_mul]
      have hsd : (s_v.det : New.LocField v) = (c_v : New.LocField v) ^ 2 := by
        change (Matrix.scalar (Fin 2) (c_v : New.LocField v)).det = _
        rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, sq]
      rw [hsd]
    rw [htr, hdet, mul_pow]
    intro h; apply hreg
    exact mul_left_cancel₀ (pow_ne_zero 2 c_v.ne_zero) (by linear_combination h)
  have hnorm' : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ' =
      γ' * σ_loc γ' := by
    have hmap_scalar {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : Aˣ) :
        Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom u) :=
      Units.ext <| Matrix.ext fun i j ↦ by
        rw [Matrix.GeneralLinearGroup.map_apply]
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar]
    have hs_map : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) s_v =
        s_w * σ_loc s_w := by
      have hloc := locMap_localNormAt F hd h2 hσ w hwσ z_w⁻¹
      rw [map_inv] at hloc
      dsimp only [s_v, s_w, σ_loc]
      rw [hmap_scalar, hmap_scalar, hloc, map_mul]
    rw [show δ' = s_v * δ from rfl, map_mul, hs_map, hnorm]
    dsimp only [γ']; rw [map_mul]
    calc s_w * σ_loc s_w * (γ * σ_loc γ)
        = s_w * (σ_loc s_w * γ) * σ_loc γ := by group
      _ = s_w * (γ * σ_loc s_w) * σ_loc γ := by
          have hσs : σ_loc s_w = Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom z_w⁻¹) :=
            hmap_scalar _ z_w⁻¹
          rw [hσs, scalar_comm_gl2_factor]
      _ = s_w * γ * (σ_loc s_w * σ_loc γ) := by group
  let Z_γ' : Subgroup (GL (Fin 2) (New.LocField w)) :=
    { carrier := {g | g * γ' * (σ_loc g)⁻¹ = γ'}, one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) * γ' * (σ_loc (a * b))⁻¹ = γ'
        rw [map_mul, mul_inv_rev]; calc a * b * γ' * ((σ_loc b)⁻¹ * (σ_loc a)⁻¹)
            = a * (b * γ' * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by group
          _ = a * γ' * (σ_loc a)⁻¹ := by rw [hb]
          _ = γ' := ha
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ * γ' * (σ_loc a⁻¹)⁻¹ = γ'
        rw [map_inv, inv_inv]; calc a⁻¹ * γ' * σ_loc a = a⁻¹ * (a * γ' * (σ_loc a)⁻¹) * σ_loc a := by rw [ha]
          _ = γ' := by group }
  have hZγ_eq : Z_γ' = Z_γ := Subgroup.ext fun g ↦ by
    change g * γ' * (σ_loc g)⁻¹ = γ' ↔ g * γ * (σ_loc g)⁻¹ = γ
    have hcomm : g * s_w = s_w * g := scalar_comm_gl2_factor z_w⁻¹ g
    have heq : g * γ' * (σ_loc g)⁻¹ = s_w * (g * γ * (σ_loc g)⁻¹) := by
      dsimp only [γ']; rw [← mul_assoc, hcomm]; group
    rw [heq]; exact mul_left_cancel_iff
  have hZδ_eq : Subgroup.centralizer {δ'} = Z_δ := by
    ext g; simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, Z_δ]
    have hcomm := scalar_comm_gl2_factor c_v g
    constructor <;> intro h
    · exact mul_left_cancel (by
        calc s_v * (δ * g) = (s_v * δ) * g := by group
          _ = g * (s_v * δ) := h
          _ = (g * s_v) * δ := by group
          _ = (s_v * g) * δ := by rw [hcomm]
          _ = s_v * (g * δ) := by group)
    · calc (s_v * δ) * g = s_v * (δ * g) := by group
        _ = s_v * (g * δ) := by rw [h]
        _ = (s_v * g) * δ := by group
        _ = (g * s_v) * δ := by rw [← hcomm]
        _ = g * (s_v * δ) := by group
  have hmatch := local_twisted_orbital_inert_and_ramified F d hd hd8 h2 hσ w hwσ γ' δ' hreg' hnorm' n
  have hTO_eq (φ : GL (Fin 2) (New.LocField w) → ℂ) :
      TO (fun g ↦ φ (s_w * g)) =
      ∑' q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ' * σ_loc q.out) := by
    rw [hZγ_eq]
    refine tsum_congr fun q ↦ ?_
    congr 1; dsimp only [γ', s_w]
    rw [← mul_assoc q.out⁻¹, scalar_comm_gl2_factor z_w⁻¹ q.out⁻¹]; group
  have hO_eq (φ : GL (Fin 2) (New.LocField v) → ℂ) :
      O (fun g ↦ φ (s_v * g)) =
      ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {δ'} : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ'}))
          (Subgroup.centralizer {δ'} ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * δ' * q.out) := by
    rw [hZδ_eq]
    refine tsum_congr fun q ↦ ?_
    congr 1; dsimp only [δ', s_v]
    rw [← mul_assoc q.out⁻¹, scalar_comm_gl2_factor (localNormAt F hd h2 hσ w hwσ z_w)⁻¹ q.out⁻¹]
    group
  have hKAvg_shift (g : GL (Fin 2) (New.LocField v)) :
      localKAvg v (localRamBaseSubgroup v) (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x)) g =
        localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n) (s_v * g) := by
    simp only [localKAvg]
    congr 1; refine tsum_congr fun k ↦ ?_
    congr 1
    dsimp only [s_v]
    rw [← mul_assoc (k.out : GL (Fin 2) (New.LocField v))⁻¹,
      scalar_comm_gl2_factor (localNormAt F hd h2 hσ w hwσ z_w)⁻¹]; group
  refine ⟨fun hinert ↦ ?_, fun hram ↦ ?_⟩
  · rw [hTO_eq, hO_eq]; exact hmatch.1 hinert
  · rw [show localKAvg v (localRamBaseSubgroup v)
        (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x)) =
        fun g ↦ localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n) (s_v * g) from
      funext hKAvg_shift, hTO_eq, hO_eq]
    exact hmatch.2 hram

end Lib.HilbertGalois
