module

public import Lib.Adelic.Adeles.IdeleModulus
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Lib.TateThesis.Adele.Topology
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Haar scaling and a Blichfeldt pigeonhole principle on `D.AdelicRing`

* `quatCoord`, `quatNrdAbs`: coordinates `D.AdelicRing ≃ (𝔸_F^f)^4` and the module
  `g ↦ |nrd g|_f` of a quaternionic idele;
* `quat_algebraNorm_eq_nrd_sq`: `N_{ℍ/R}(x) = nrd(x)^2`;
* `quat_haar_image_mul_left`: left multiplication by `g` scales Haar measure by `|nrd g|_f^2`;
* `finAdele_haar_pigeonhole`, `quat_blichfeldt`: more than `|nrd g|_f^{-2}` points of a compact
  open lattice `Λ ⊇ g Λ` contain two distinct points congruent modulo `g Λ`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section HaarScaling

/-- The regular norm of a quaternion algebra is the square of the reduced norm. -/
theorem quat_algebraNorm_eq_nrd_sq {R : Type*} [CommRing R] (a b : R) (x : ℍ[R, a, b]) :
    Algebra.norm R x = quatNrd x ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (QuaternionAlgebra.basisOneIJK a 0 b) x]
  have hM : Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK a 0 b) x =
      !![x.re, a * x.imI, b * x.imJ, -(a * b) * x.imK;
         x.imI, x.re, b * x.imK, -(b * x.imJ);
         x.imJ, -(a * x.imK), x.re, a * x.imI;
         x.imK, -x.imJ, x.imI, x.re] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;>
      simp [QuaternionAlgebra.basisOneIJK, Module.Basis.coe_ofEquivFun]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, quatNrd, Fin.succAbove]
  ring

variable {F : Type} [Field F] [NumberField F]

-- Two Borel `MeasurableSpace` instances on `𝔸_F^f` are in scope here; Haar-measure lemmas such as
-- `New.map_mulVec_haar_finAdele` are stated for Tau Ceti's one, which is therefore preferred.
attribute [local instance 10000] IsDedekindDomain.FiniteAdeleRing.instMeasurableSpace

/-- Coordinates `D.AdelicRing ≃ (𝔸_F^f)^4`, `y ↦ ![y.re, y.imI, y.imJ, y.imK]` (a homeomorphism
for the scoped topology of `D.AdelicRing`). -/
abbrev quatCoord (D : QuatAlg F) : D.AdelicRing ≃ (Fin 4 → New.𝔸f F) :=
  QuaternionAlgebra.equivTuple _ _ _

/-- The module `g ↦ |nrd g|_f = ∏_v ‖nrd g_v‖_v` of a quaternionic finite idele. -/
def quatNrdAbs (D : QuatAlg F) : D.QuatAdelic →* ℝ :=
  New.finIdeleAbs.comp (Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom)

/-- The module of a quaternionic finite idele is positive. -/
theorem quatNrdAbs_pos (D : QuatAlg F) (g : D.QuatAdelic) : 0 < quatNrdAbs D g :=
  New.ideleAbs_pos

/-- **Haar scaling**: left multiplication by `g ∈ Dˣ(𝔸_F^f)` multiplies the Haar measure of a
compact set (read in coordinates) by `|nrd g|_f ^ 2`. -/
theorem quat_haar_image_mul_left (D : QuatAlg F) (μ : MeasureTheory.Measure (Fin 4 → New.𝔸f F))
    [μ.IsAddHaarMeasure] (g : D.QuatAdelic) {S : Set D.AdelicRing} (hS : IsCompact S) :
    μ (quatCoord D '' ((fun y ↦ (g : D.AdelicRing) * y) '' S)) =
      ENNReal.ofReal (quatNrdAbs D g ^ 2) * μ (quatCoord D '' S) := by
  let b := QuaternionAlgebra.basisOneIJK
    (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  let A : GL (Fin 4) (New.𝔸f F) := Units.map (Algebra.leftMulMatrix b).toMonoidHom g
  have hcoord : ∀ y : D.AdelicRing, quatCoord D y = b.repr y := fun y ↦ by
    ext i
    rw [QuaternionAlgebra.coe_basisOneIJK_repr, QuaternionAlgebra.equivTuple_apply]
  have hmul : ∀ y : D.AdelicRing, quatCoord D ((g : D.AdelicRing) * y) = A.val *ᵥ quatCoord D y := by
    intro y
    rw [hcoord, hcoord, ← Algebra.leftMulMatrix_mulVec_repr]
    rfl
  have himg : quatCoord D '' ((fun y ↦ (g : D.AdelicRing) * y) '' S) =
      (fun x : Fin 4 → New.𝔸f F ↦ A⁻¹.val *ᵥ x) ⁻¹' (quatCoord D '' S) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [hmul, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec]
    · rintro ⟨y, hy, hy_eq⟩
      refine ⟨y, hy, ?_⟩
      rw [hmul, hy_eq, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
  have hS_meas : MeasurableSet (quatCoord D '' S) :=
    (hS.image (continuous_induced_dom : Continuous (quatCoord D))).isClosed.measurableSet
  have hmap := New.map_mulVec_haar_finAdele μ A⁻¹
  have hmap_apply : μ.map (fun x : Fin 4 → New.𝔸f F ↦ A⁻¹.val *ᵥ x) (quatCoord D '' S) =
      μ ((fun x : Fin 4 → New.𝔸f F ↦ A⁻¹.val *ᵥ x) ⁻¹' (quatCoord D '' S)) :=
    MeasureTheory.Measure.map_apply (by fun_prop) hS_meas
  rw [himg, ← hmap_apply, hmap, smul_apply, smul_eq_mul]
  congr 2
  have hdet : A.det = (Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom g) ^ 2 := by
    ext1
    change (Algebra.leftMulMatrix b (g : D.AdelicRing)).det = quatNrd (g : D.AdelicRing) ^ 2
    rw [← Algebra.norm_eq_matrix_det b, quat_algebraNorm_eq_nrd_sq]
  rw [map_inv, map_inv, inv_inv, hdet, map_pow, quatNrdAbs, MonoidHom.comp_apply]

/-- **Measure pigeonhole**: if the translates `f i + H` of a measurable set `H` closed under
subtraction all lie in `L` and `μ L < #ι * μ H`, two distinct points are congruent modulo `H`. -/
theorem finAdele_haar_pigeonhole (μ : MeasureTheory.Measure (Fin 4 → New.𝔸f F))
    [μ.IsAddHaarMeasure] {L H : Set (Fin 4 → New.𝔸f F)} (hH : MeasurableSet H)
    (hsub : ∀ a ∈ H, ∀ b ∈ H, b - a ∈ H) {ι : Type} [Fintype ι] (f : ι → Fin 4 → New.𝔸f F)
    (hf : ∀ i, ∀ h ∈ H, f i + h ∈ L) (hμ : μ L < Fintype.card ι * μ H) :
    ∃ i j, i ≠ j ∧ f i - f j ∈ H := by
  by_contra! hdisj
  let S : ι → Set (Fin 4 → New.𝔸f F) := fun i ↦ (fun x ↦ -f i + x) ⁻¹' H
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    hH.preimage (continuous_const_add (-f i)).measurable
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hdiff : f i - f j ∈ H := by
      have heq : f i - f j = (-f j + x) - (-f i + x) := by abel
      exact heq ▸ hsub (-f i + x) hxi (-f j + x) hxj
    exact hdisj i j hij hdiff
  have hS_sub : (⋃ i : ι, S i) ⊆ L := by
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    have hfx : f i + (-f i + x) = x := add_neg_cancel_left (f i) x
    rw [← hfx]
    exact hf i (-f i + x) hxi
  have hS_meas_eq : ∀ i, μ (S i) = μ H := fun i ↦
    MeasureTheory.measure_preimage_add μ (-f i) H
  have h_sum : ∑ i : ι, μ (S i) = Fintype.card ι * μ H := by
    simp [hS_meas_eq]
  have h_union : μ (⋃ i : ι, S i) = ∑ i : ι, μ (S i) :=
    (MeasureTheory.measure_iUnion hS_disj hS_meas).trans (tsum_fintype _)
  have h_le : (Fintype.card ι : ENNReal) * μ H ≤ μ L := by
    rw [← h_sum, ← h_union]
    exact MeasureTheory.measure_mono hS_sub
  exact not_lt_of_ge h_le hμ

/-- **Blichfeldt principle for quaternionic lattices**: let `Λ ⊆ D.AdelicRing` be a compact open
additive subgroup and `g Λ ⊆ Λ`. Any family of more than `|nrd g|_f^{-2}` points of `Λ` contains
two points with distinct indices whose difference lies in `g Λ`. -/
theorem quat_blichfeldt (D : QuatAlg F) (Λ : AddSubgroup D.AdelicRing)
    (hΛc : IsCompact (Λ : Set D.AdelicRing)) (hΛo : IsOpen (Λ : Set D.AdelicRing))
    (g : D.QuatAdelic) (hg : ∀ y ∈ Λ, (g : D.AdelicRing) * y ∈ Λ) {ι : Type} [Fintype ι]
    (f : ι → D.AdelicRing) (hf : ∀ i, f i ∈ Λ)
    (hcard : 1 < (Fintype.card ι : ℝ) * quatNrdAbs D g ^ 2) :
    ∃ i j, i ≠ j ∧ ∃ y ∈ Λ, f i - f j = (g : D.AdelicRing) * y := by
  let e : D.AdelicRing ≃ₜ (Fin 4 → New.𝔸f F) :=
    { toEquiv := quatCoord D
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_id : Continuous (fun x : Fin 4 → New.𝔸f F ↦ x)).congr
          (fun x ↦ ((quatCoord D).apply_symm_apply x).symm)) }
  let eAdd : D.AdelicRing ≃+ (Fin 4 → New.𝔸f F) :=
    QuaternionAlgebra.addEquivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  let μ : MeasureTheory.Measure (Fin 4 → New.𝔸f F) := MeasureTheory.Measure.addHaar
  let L : Set (Fin 4 → New.𝔸f F) := quatCoord D '' (Λ : Set D.AdelicRing)
  let H : Set (Fin 4 → New.𝔸f F) :=
    quatCoord D '' ((fun y ↦ (g : D.AdelicRing) * y) '' (Λ : Set D.AdelicRing))
  have : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  have hHc : IsCompact H :=
    (hΛc.image (continuous_const.mul continuous_id)).image e.continuous
  have hHm : MeasurableSet H := hHc.isClosed.measurableSet
  have hLc : IsCompact L := hΛc.image e.continuous
  have hLo : IsOpen L := e.isOpen_image.mpr hΛo
  have hL_pos : 0 < μ L := hLo.measure_pos μ ⟨quatCoord D 0, 0, Λ.zero_mem, rfl⟩
  have hL_ne_top : μ L ≠ ⊤ := hLc.measure_lt_top.ne
  have hsub : ∀ a ∈ H, ∀ b ∈ H, b - a ∈ H := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(g : D.AdelicRing) * (y - x), ⟨y - x, Λ.sub_mem hy hx, rfl⟩, ?_⟩
    rw [mul_sub]
    exact eAdd.map_sub ((g : D.AdelicRing) * y) ((g : D.AdelicRing) * x)
  have hf' : ∀ i, ∀ h ∈ H, quatCoord D (f i) + h ∈ L := by
    rintro i _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨f i + (g : D.AdelicRing) * y, Λ.add_mem (hf i) (hg y hy), ?_⟩
    simp
  have hμH : μ H = ENNReal.ofReal (quatNrdAbs D g ^ 2) * μ L :=
    quat_haar_image_mul_left D μ g hΛc
  have hμ_lt : μ L < Fintype.card ι * μ H := by
    rw [hμH, ← mul_assoc]
    have hcoeff : (1 : ENNReal) < (Fintype.card ι : ENNReal) * ENNReal.ofReal (quatNrdAbs D g ^ 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hcard
    simpa [mul_comm] using ENNReal.mul_lt_mul_right hL_pos.ne' hL_ne_top hcoeff
  obtain ⟨i, j, hij, hdiff⟩ :=
    finAdele_haar_pigeonhole μ hHm hsub (fun i ↦ quatCoord D (f i)) hf' hμ_lt
  refine ⟨i, j, hij, ?_⟩
  have hdiff' : quatCoord D (f i - f j) ∈ H := by
    change eAdd (f i - f j) ∈ H
    rw [eAdd.map_sub]
    exact hdiff
  obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hdiff'
  exact ⟨y, hy, (quatCoord D).injective hz.symm⟩

end HaarScaling

end Lib.HilbertGalois.BaseChange
