module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Lib.HilbertGalois.BaseChange.QuatMinkowskiBox
import Lib.HilbertGalois.BaseChange.QuatOrbitalStabAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalStabAux2
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Stabilizers modulo center, weight scalars, and Galois intertwiner

Defines `quatCenterSubgroup`, central-scalar action of `weightRep`, `galoisIntertwiner` stability
and trace commutation on `DefiniteQuatFormsChar`, and discrete stabilizer finiteness modulo `Fˣ`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section QuatOrbitalStab

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Central scalar subgroup `Fˣ` embedded in `D.Carrierˣ`. -/
def quatCenterSubgroup (D : QuatAlg F) : Subgroup D.Carrierˣ :=
  (Units.map (algebraMap F D.Carrier).toMonoidHom).range

instance instNormalQuatCenterSubgroup (D : QuatAlg F) : (quatCenterSubgroup D).Normal where
  conj_mem _ hn g := by
    rcases hn with ⟨a, rfl⟩
    refine ⟨a, Units.ext ?_⟩
    symm
    change (g : D.Carrier) * algebraMap F D.Carrier a.val * (g⁻¹ : D.Carrierˣ).val = _
    rw [← Algebra.commutes, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rfl

/-- On a central scalar `a ∈ Fˣ`, parallel weight `k` acts by `(Algebra.norm ℚ (a : F))^(k - 2)`. -/
theorem weightRep_central_scalar (D : QuatAlg F) (k : ℕ) (a : Fˣ) :
    D.weightRep (QuatWeight.parallel k) (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
      ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) •
        (1 : Module.End ℂ (QuatWeightSpace F (QuatWeight.parallel k))) :=
  stabAux_weightRep_central_scalar D k a

/-- For totally definite `D`, `K ≤ D.adelicOrderUnits 𝒪`, and `r₁, r₂, h ∈ Dˣ(𝔸_F^f)`, only
finitely many classes `q ∈ Dˣ ⧸ Fˣ` satisfy `r₁⁻¹ q r₂ ∈ Z · h K`. -/
theorem finite_class_coset_mod_center (D : QuatAlg F) (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder)
    (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪) (r₁ r₂ h : D.QuatAdelic) :
    {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      r₁⁻¹ * D.diagEmb q.out * r₂ ∈
        (D.scalarAdelic.range : Set D.QuatAdelic) * {h} * (K : Set D.QuatAdelic)}.Finite := by
  classical
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  let cMap := New.finIdeleClassGroup (K := F)
  let rep : ClassGroup (𝓞 F) → (New.𝔸f F)ˣ := fun cl ↦
    if hcl : ∃ z, cMap z = cl then hcl.choose else 1
  have hrep (z : (New.𝔸f F)ˣ) : ∃ (a : Fˣ) (u₀ : (New.𝔸f F)ˣ),
      u₀ ∈ New.idelesUnitOff ∅ ∧ z = New.principalIdele a * (rep (cMap z) * u₀) := by
    have hcl : ∃ z', cMap z' = cMap z := ⟨z, rfl⟩
    have hrep_eq : cMap (rep (cMap z)) = cMap z := by
      dsimp only [rep]; split_ifs; exact ‹∃ z', cMap z' = cMap z›.choose_spec
    have hker : z * (rep (cMap z))⁻¹ ∈ cMap.ker := by
      simp only [cMap, MonoidHom.mem_ker, map_mul, map_inv, hrep_eq, mul_inv_cancel]
    rw [New.ker_finIdeleClassGroup, Subgroup.mem_sup] at hker
    obtain ⟨_, ⟨a, rfl⟩, u₀, hu₀, heq⟩ := hker
    refine ⟨a, u₀, hu₀, ?_⟩
    calc z = (z * (rep (cMap z))⁻¹) * rep (cMap z) := by group
      _ = New.principalIdele a * u₀ * rep (cMap z) := by rw [heq]
      _ = New.principalIdele a * (rep (cMap z) * u₀) := by rw [mul_assoc, mul_comm u₀]
  obtain ⟨C_𝒪, hC_𝒪, h_sub_𝒪⟩ := stabAux_exists_compact_superset_adelicOrderUnits D 𝒪
  let C_F : Set (New.𝔸f F)ˣ := ⋃ cl : ClassGroup (𝓞 F),
    (fun u₀ ↦ rep cl * u₀) '' (New.idelesUnitOff (K := F) ∅ : Set (New.𝔸f F)ˣ)
  have hC_F : IsCompact C_F := isCompact_iUnion fun _ ↦
    New.isCompact_idelesUnitOff_empty.image (continuous_const.mul continuous_id)
  let K_comp : Set D.QuatAdelic := (fun p : (New.𝔸f F)ˣ × D.QuatAdelic ↦
    D.scalarAdelic p.1 * (r₁ * h * p.2 * r₂⁻¹)) '' (C_F ×ˢ C_𝒪)
  have hK_comp : IsCompact K_comp := (hC_F.prod hC_𝒪).image <|
    ((continuous_algebraMap (New.𝔸f F) D.AdelicRing).units_map.comp continuous_fst).mul
      (((continuous_const.mul continuous_snd).mul continuous_const))
  let a_ad : New.𝔸f F := algebraMap F (New.𝔸f F) D.a
  let b_ad : New.𝔸f F := algebraMap F (New.𝔸f F) D.b
  let e := QuaternionAlgebra.equivTuple a_ad 0 b_ad
  let Λ₀ : Set D.AdelicRing := e ⁻¹' (Set.univ.pi fun _ ↦ (New.Ô F : Set (New.𝔸f F)))
  have hΛ₀_eq (z : D.AdelicRing) : z ∈ Λ₀ ↔
      z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F := by
    simp only [Λ₀, Set.mem_preimage, Set.mem_univ_pi, e, QuaternionAlgebra.equivTuple_apply, SetLike.mem_coe]
    exact ⟨fun hf ↦ ⟨hf 0, hf 1, hf 2, hf 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  have hΛ₀o : IsOpen Λ₀ :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).preimage continuous_induced_dom
  obtain ⟨M₀, hM₀, hM₀_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F
    (hK_comp.image Units.continuous_val) (hΛ₀o.mem_nhds ((hΛ₀_eq 0).mpr ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩))
  obtain ⟨M₁, hM₁, hM₁_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F
    ((hK_comp.image continuous_inv).image Units.continuous_val)
    (hΛ₀o.mem_nhds ((hΛ₀_eq 0).mpr ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩))
  obtain ⟨N_ab, hN_ab, hN_ab_mem⟩ := New.exists_forall_mul_mem_Ô ![a_ad, b_ad, a_ad * b_ad]
  have hK₁ : N_ab * M₁ ^ 2 ≠ 0 := by positivity
  let K₁_unit : Fˣ := (Nat.cast_ne_zero.mpr hK₁).isUnit.unit
  let c_low : ℝ := New.finIdeleAbs (New.principalIdele K₁_unit)
  obtain ⟨R, _, h_dirichlet⟩ := stabAux_exists_sq_unit_mul_infPlace_le (F := F) c_low⁻¹ (inv_pos.mpr New.ideleAbs_pos)
  have h_ab_pos (w : InfinitePlace F) :
      0 < -Lib.HilbertModularForms.realEmb w D.a ∧ 0 < -Lib.HilbertModularForms.realEmb w D.b :=
    let hab := Carayol.realEmb_a_b_neg_of_not_split (hD w); ⟨neg_pos.mpr hab.1, neg_pos.mpr hab.2⟩
  let B₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦
    max (Real.sqrt R) (max (Real.sqrt (R / (-Lib.HilbertModularForms.realEmb w D.a)))
      (max (Real.sqrt (R / (-Lib.HilbertModularForms.realEmb w D.b)))
        (Real.sqrt (R / ((-Lib.HilbertModularForms.realEmb w D.a) * (-Lib.HilbertModularForms.realEmb w D.b))))))
  let S_int : Set F := {z : F | IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ (M₀ : ℝ) * B₀}
  have hS_fin : S_int.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ ((M₀ : ℝ) * B₀)
  let S_quat : Set D.Carrierˣ := {γ'' : D.Carrierˣ |
    (M₀ : F) * (γ'' : D.Carrier).re ∈ S_int ∧ (M₀ : F) * (γ'' : D.Carrier).imI ∈ S_int ∧
    (M₀ : F) * (γ'' : D.Carrier).imJ ∈ S_int ∧ (M₀ : F) * (γ'' : D.Carrier).imK ∈ S_int}
  have hS_quat_fin : S_quat.Finite := by
    let φ : D.Carrierˣ → F × F × F × F := fun γ'' ↦
      ((M₀ : F) * (γ'' : D.Carrier).re, (M₀ : F) * (γ'' : D.Carrier).imI,
       (M₀ : F) * (γ'' : D.Carrier).imJ, (M₀ : F) * (γ'' : D.Carrier).imK)
    have hinj : Function.Injective φ := fun x y hxy ↦ by
      have hM0F : (M₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hM₀
      exact Units.ext (QuaternionAlgebra.ext (mul_left_cancel₀ hM0F (congrArg Prod.fst hxy))
        (mul_left_cancel₀ hM0F (congrArg (fun p ↦ p.2.1) hxy))
        (mul_left_cancel₀ hM0F (congrArg (fun p ↦ p.2.2.1) hxy))
        (mul_left_cancel₀ hM0F (congrArg (fun p ↦ p.2.2.2) hxy)))
    exact (hS_fin.prod (hS_fin.prod (hS_fin.prod hS_fin))).preimage hinj.injOn
  refine (hS_quat_fin.image (QuotientGroup.mk : D.Carrierˣ → D.Carrierˣ ⧸ quatCenterSubgroup D)).subset ?_
  rintro q ⟨_, ⟨_, ⟨z, rfl⟩, h₀, hh₀, rfl⟩, k, hk, heq⟩
  rw [Set.mem_singleton_iff] at hh₀; rw [hh₀] at heq
  obtain ⟨a, u₀, hu₀, hz_eq⟩ := hrep z
  let γ' : D.Carrierˣ := (Units.map (algebraMap F D.Carrier).toMonoidHom a)⁻¹ * q.out
  have hγ'_mem : D.diagEmb γ' ∈ K_comp := by
    have hdiag_a : D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
        D.scalarAdelic (New.principalIdele a) := by
      refine Units.ext ?_; ext <;> simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]
    have hcent (w : (New.𝔸f F)ˣ) (g : D.QuatAdelic) : D.scalarAdelic w * g = g * D.scalarAdelic w :=
      Units.ext (Algebra.commutes (w : New.𝔸f F) (g : D.AdelicRing))
    refine ⟨(rep (cMap z) * u₀, k), ⟨Set.mem_iUnion.mpr ⟨cMap z, u₀, hu₀, rfl⟩, h_sub_𝒪 (hK_le hk)⟩, ?_⟩
    rw [map_mul, map_inv, hdiag_a]
    have hz_comm : D.scalarAdelic (New.principalIdele a) * D.scalarAdelic (rep (cMap z) * u₀) = D.scalarAdelic z := by
      rw [← map_mul, ← hz_eq]
    change D.scalarAdelic z * h * k = r₁⁻¹ * D.diagEmb q.out * r₂ at heq
    calc D.scalarAdelic (rep (cMap z) * u₀) * (r₁ * h * k * r₂⁻¹)
        = (D.scalarAdelic (New.principalIdele a))⁻¹ * (D.scalarAdelic (New.principalIdele a) * (r₁ * (D.scalarAdelic (rep (cMap z) * u₀) * h * k) * r₂⁻¹)) := by
          rw [inv_mul_cancel_left]; simp only [mul_assoc, hcent (rep (cMap z) * u₀)]
      _ = (D.scalarAdelic (New.principalIdele a))⁻¹ * (r₁ * (D.scalarAdelic z * h * k) * r₂⁻¹) := by
          congr 1; rw [← hz_comm]; simp only [mul_assoc]
          rw [← mul_assoc r₁ (D.scalarAdelic (New.principalIdele a)),
            ← hcent (New.principalIdele a) r₁, mul_assoc]
      _ = (D.scalarAdelic (New.principalIdele a))⁻¹ * D.diagEmb q.out := by rw [heq]; group
  have hM₀_int : IsIntegral ℤ ((M₀ : F) * (γ' : D.Carrier).re) ∧
      IsIntegral ℤ ((M₀ : F) * (γ' : D.Carrier).imI) ∧
      IsIntegral ℤ ((M₀ : F) * (γ' : D.Carrier).imJ) ∧
      IsIntegral ℤ ((M₀ : F) * (γ' : D.Carrier).imK) := by
    have hmem := (hΛ₀_eq _).mp (hM₀_mem _ ⟨D.diagEmb γ', hγ'_mem, rfl⟩)
    simp only [← New.algebraMap_mem_Ô, map_mul, map_natCast]
    exact ⟨by simpa [QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hmem.1,
           by simpa [QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hmem.2.1,
           by simpa [QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hmem.2.2.1,
           by simpa [QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hmem.2.2.2⟩
  have hnorm_le : |((Algebra.norm ℚ (D.nrd (γ' : D.Carrier)) : ℚ) : ℝ)| ≤ c_low⁻¹ := by
    have hmem := (hΛ₀_eq _).mp (hM₁_mem _ ⟨(D.diagEmb γ')⁻¹, ⟨D.diagEmb γ', hγ'_mem, rfl⟩, rfl⟩)
    have hsm : ((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).re ∈ New.Ô F ∧
        ((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).imI ∈ New.Ô F ∧
        ((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).imJ ∈ New.Ô F ∧
        ((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).imK ∈ New.Ô F := hmem
    have hnrd_mem : (K₁_unit : New.𝔸f F) * quatNrd (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing) ∈ New.Ô F := by
      have heq2 : (K₁_unit : New.𝔸f F) * quatNrd (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing) =
          (N_ab : New.𝔸f F) * (((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).re ^ 2) -
          (N_ab * a_ad) * (((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).imI ^ 2) -
          (N_ab * b_ad) * (((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).imJ ^ 2) +
          (N_ab * (a_ad * b_ad)) * (((M₁ : New.𝔸f F) • (((D.diagEmb γ')⁻¹ : D.QuatAdelic) : D.AdelicRing)).imK ^ 2) := by
        simp [K₁_unit, quatNrd]; ring
      rw [heq2]
      exact add_mem (sub_mem (sub_mem (mul_mem (natCast_mem _ _) (pow_mem hsm.1 2))
        (mul_mem (hN_ab_mem 0) (pow_mem hsm.2.1 2))) (mul_mem (hN_ab_mem 1) (pow_mem hsm.2.2.1 2)))
        (mul_mem (hN_ab_mem 2) (pow_mem hsm.2.2.2 2))
    have hle := stabAux_finIdeleAbs_le_one_of_mem_Ô
      (x := New.principalIdele K₁_unit * (Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom (D.diagEmb γ'))⁻¹)
      (by simpa [New.principalIdele, map_inv] using hnrd_mem)
    rw [map_mul, map_inv, ← div_eq_mul_inv] at hle
    change New.finIdeleAbs (New.principalIdele K₁_unit) / quatNrdAbs D (D.diagEmb γ') ≤ 1 at hle
    rw [div_le_one (quatNrdAbs_pos D _), quatNrdAbs_diagEmb] at hle
    have hpos : 0 < |((Algebra.norm ℚ (D.nrd (γ' : D.Carrier)) : ℚ) : ℝ)| :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (γ'.isUnit.map D.nrd.toMonoidHom).ne_zero))
    exact (le_inv_comm₀ New.ideleAbs_pos hpos).mp hle
  obtain ⟨u, hu⟩ := h_dirichlet (γ'.isUnit.map D.nrd.toMonoidHom).unit hnorm_le
  let u_D : D.Carrierˣ := Units.map (algebraMap F D.Carrier).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
  let γ'' : D.Carrierˣ := u_D * γ'
  refine ⟨γ'', ?_, ?_⟩
  · have h_nrd_le (w : InfinitePlace F) : Lib.HilbertModularForms.realEmb w (D.nrd (γ'' : D.Carrier)) ≤ R := by
      have hnrd_eq : D.nrd (γ'' : D.Carrier) = (u : F) ^ 2 * D.nrd (γ' : D.Carrier) := by
        simp [γ'', u_D, QuatAlg.nrd, quatNrd, sq]; ring
      have hw_eq : w (D.nrd (γ'' : D.Carrier)) = Lib.HilbertModularForms.realEmb w (D.nrd (γ'' : D.Carrier)) := by
        rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
        exact (Complex.norm_real _).trans (abs_of_nonneg (Carayol.realEmb_nrd_pos_of_not_split (hD w) γ''.ne_zero).le)
      rw [← hw_eq, hnrd_eq]; exact hu w
    have h_coord_bound (w : InfinitePlace F) :
        w (γ'' : D.Carrier).re ≤ B₀ ∧ w (γ'' : D.Carrier).imI ≤ B₀ ∧
        w (γ'' : D.Carrier).imJ ≤ B₀ ∧ w (γ'' : D.Carrier).imK ≤ B₀ := by
      have hab := h_ab_pos w
      set r := Lib.HilbertModularForms.realEmb w (γ'' : D.Carrier).re
      set i := Lib.HilbertModularForms.realEmb w (γ'' : D.Carrier).imI
      set j := Lib.HilbertModularForms.realEmb w (γ'' : D.Carrier).imJ
      set k' := Lib.HilbertModularForms.realEmb w (γ'' : D.Carrier).imK
      set a_w := -Lib.HilbertModularForms.realEmb w D.a
      set b_w := -Lib.HilbertModularForms.realEmb w D.b
      have hnrd_sum : r ^ 2 + a_w * i ^ 2 + b_w * j ^ 2 + (a_w * b_w) * k' ^ 2 ≤ R := by
        have heq : Lib.HilbertModularForms.realEmb w (D.nrd (γ'' : D.Carrier)) =
            r ^ 2 + a_w * i ^ 2 + b_w * j ^ 2 + (a_w * b_w) * k' ^ 2 := by
          simp [QuatAlg.nrd, quatNrd, r, i, j, k', a_w, b_w]; ring
        linarith [h_nrd_le w]
      have h0 : 0 ≤ r ^ 2 := sq_nonneg _; have h1 : 0 ≤ a_w * i ^ 2 := mul_nonneg hab.1.le (sq_nonneg _)
      have h2 : 0 ≤ b_w * j ^ 2 := mul_nonneg hab.2.le (sq_nonneg _)
      have h3 : 0 ≤ (a_w * b_w) * k' ^ 2 := mul_nonneg (mul_nonneg hab.1.le hab.2.le) (sq_nonneg _)
      have hw_real (z : F) : w z = |Lib.HilbertModularForms.realEmb w z| := by
        rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w),
          Complex.norm_real, Real.norm_eq_abs]
        rfl
      have hle_B (x c : ℝ) (hc : 0 < c) (hx : c * x ^ 2 ≤ R) (hsqrt : Real.sqrt (R / c) ≤ B₀) : |x| ≤ B₀ :=
        (Real.abs_le_sqrt ((le_div_iff₀ hc).mpr (by linarith))).trans hsqrt
      have hle_sup := Finset.le_sup' (fun w' : InfinitePlace F ↦
        max (Real.sqrt R) (max (Real.sqrt (R / (-Lib.HilbertModularForms.realEmb w' D.a)))
          (max (Real.sqrt (R / (-Lib.HilbertModularForms.realEmb w' D.b)))
            (Real.sqrt (R / ((-Lib.HilbertModularForms.realEmb w' D.a) * (-Lib.HilbertModularForms.realEmb w' D.b))))))) (Finset.mem_univ w)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hw_real]; exact hle_B r 1 one_pos (by linarith) (by rw [div_one]; exact (le_max_left _ _).trans hle_sup)
      · rw [hw_real]; exact hle_B i a_w hab.1 (by linarith) ((le_max_left _ _ |>.trans (le_max_right _ _)).trans hle_sup)
      · rw [hw_real]; exact hle_B j b_w hab.2 (by linarith) (((le_max_left _ _ |>.trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle_sup)
      · rw [hw_real]; exact hle_B k' (a_w * b_w) (mul_pos hab.1 hab.2) (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hle_sup)
    have h_S_int (c : F) (hc : IsIntegral ℤ ((M₀ : F) * c))
        (hbd : ∀ w : InfinitePlace F, w ((u : F) * c) ≤ B₀) : (M₀ : F) * ((u : F) * c) ∈ S_int := by
      refine ⟨by rw [show (M₀ : F) * ((u : F) * c) = (u : F) * ((M₀ : F) * c) by ring]; exact u.val.isIntegral_coe.mul hc, fun φ ↦ ?_⟩
      have hφ : ‖φ ((M₀ : F) * ((u : F) * c))‖ = (M₀ : ℝ) * (InfinitePlace.mk φ) ((u : F) * c) := by
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]; rfl
      rw [hφ]; exact mul_le_mul_of_nonneg_left (hbd (InfinitePlace.mk φ)) (Nat.cast_nonneg _)
    have hre : (γ'' : D.Carrier).re = (u : F) * (γ' : D.Carrier).re := by simp [γ'', u_D]
    have himI : (γ'' : D.Carrier).imI = (u : F) * (γ' : D.Carrier).imI := by simp [γ'', u_D]
    have himJ : (γ'' : D.Carrier).imJ = (u : F) * (γ' : D.Carrier).imJ := by simp [γ'', u_D]
    have himK : (γ'' : D.Carrier).imK = (u : F) * (γ' : D.Carrier).imK := by simp [γ'', u_D]
    exact ⟨hre ▸ h_S_int _ hM₀_int.1 fun w ↦ hre ▸ (h_coord_bound w).1,
           himI ▸ h_S_int _ hM₀_int.2.1 fun w ↦ himI ▸ (h_coord_bound w).2.1,
           himJ ▸ h_S_int _ hM₀_int.2.2.1 fun w ↦ himJ ▸ (h_coord_bound w).2.2.1,
           himK ▸ h_S_int _ hM₀_int.2.2.2 fun w ↦ himK ▸ (h_coord_bound w).2.2.2⟩
  · have hq_out : QuotientGroup.mk (s := quatCenterSubgroup D) q.out = q := QuotientGroup.out_eq' q
    rw [← hq_out, QuotientGroup.eq]
    have hcomm (x : Fˣ) (g : D.Carrierˣ) :
        Units.map (algebraMap F D.Carrier).toMonoidHom x * g =
          g * Units.map (algebraMap F D.Carrier).toMonoidHom x :=
      Units.ext (Algebra.commutes _ _)
    have hdiff : γ''⁻¹ * q.out = Units.map (algebraMap F D.Carrier).toMonoidHom
        (a * (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)⁻¹) := by
      have h1 : γ''⁻¹ * q.out = (q.out)⁻¹ * (Units.map (algebraMap F D.Carrier).toMonoidHom
          (a * (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)⁻¹) * q.out) := by
        simp only [γ'', γ', u_D, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc]
      rw [h1, hcomm _ q.out, inv_mul_cancel_left]
    rw [hdiff]; exact ⟨_, rfl⟩

/-- The stabilizer `Dˣ ∩ r (Z ⊔ K) r⁻¹` has finite positive index over `quatCenterSubgroup D`. -/
theorem relIndex_quatCenter_stab_pos (D : QuatAlg F) (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder)
    (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪) (r : D.QuatAdelic) :
    0 < (quatCenterSubgroup D).relIndex
      ((ConjAct.toConjAct r • (D.scalarAdelic.range ⊔ K)).comap D.diagEmb) := by
  let G := (ConjAct.toConjAct r • (D.scalarAdelic.range ⊔ K)).comap D.diagEmb
  let H := (quatCenterSubgroup D).subgroupOf G
  have hfin_coset := finite_class_coset_mod_center D hD 𝒪 K hK_le r r 1
  let f : G ⧸ H → {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      r⁻¹ * D.diagEmb q.out * r ∈
        (D.scalarAdelic.range : Set D.QuatAdelic) * {1} * (K : Set D.QuatAdelic)} := fun x ↦
    ⟨QuotientGroup.mk x.out.1, by
      change r⁻¹ * D.diagEmb (QuotientGroup.mk (s := quatCenterSubgroup D) x.out.1).out * r ∈
        (D.scalarAdelic.range : Set D.QuatAdelic) * {1} * (K : Set D.QuatAdelic)
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (quatCenterSubgroup D) x.out.1
      rcases c with ⟨c_val, a, ha⟩
      have hx : r⁻¹ * D.diagEmb x.out.1 * r ∈ (D.scalarAdelic.range ⊔ K : Subgroup D.QuatAdelic) := by
        have hx' := x.out.2
        change D.diagEmb x.out.1 ∈ ConjAct.toConjAct r • (D.scalarAdelic.range ⊔ K) at hx'
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx'
        simpa [ConjAct.smul_def] using hx'
      have hcent (w : (New.𝔸f F)ˣ) (g : D.QuatAdelic) : D.scalarAdelic w * g = g * D.scalarAdelic w :=
        Units.ext (Algebra.commutes (w : New.𝔸f F) (g : D.AdelicRing))
      have hsup : ∃ z : (New.𝔸f F)ˣ, ∃ k ∈ K, D.scalarAdelic z * k = r⁻¹ * D.diagEmb x.out.1 * r := by
        rw [Subgroup.sup_eq_closure] at hx
        refine Subgroup.closure_induction ?_ ⟨1, 1, K.one_mem, by simp⟩ ?_ ?_ hx
        · rintro y (⟨z, rfl⟩ | hy)
          · exact ⟨z, 1, K.one_mem, mul_one _⟩
          · exact ⟨1, y, hy, by simp⟩
        · rintro _ _ _ _ ⟨z₁, k₁, hk₁, rfl⟩ ⟨z₂, k₂, hk₂, rfl⟩
          exact ⟨z₁ * z₂, k₁ * k₂, K.mul_mem hk₁ hk₂, by
            rw [map_mul]; simp only [mul_assoc]
            rw [← mul_assoc (D.scalarAdelic z₂) k₁, hcent z₂ k₁]; group⟩
        · rintro _ _ ⟨z, k, hk, rfl⟩
          exact ⟨z⁻¹, k⁻¹, K.inv_mem hk, by
            rw [map_inv, mul_inv_rev, ← map_inv, hcent z⁻¹ k⁻¹]⟩
      obtain ⟨z, k, hk, hzk⟩ := hsup
      have hdiag_a : D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
          D.scalarAdelic (New.principalIdele a) := by
        refine Units.ext ?_; ext <;> simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]
      refine ⟨D.scalarAdelic (z * New.principalIdele a) * 1, ⟨D.scalarAdelic (z * New.principalIdele a),
        ⟨_, rfl⟩, 1, rfl, rfl⟩, k, hk, ?_⟩
      rw [hc]
      simp only [← ha, map_mul, hdiag_a]
      symm
      calc r⁻¹ * (D.diagEmb x.out.1 * D.scalarAdelic (New.principalIdele a)) * r
          = (r⁻¹ * D.diagEmb x.out.1 * r) * D.scalarAdelic (New.principalIdele a) := by
            simp only [mul_assoc, hcent (New.principalIdele a)]
        _ = (D.scalarAdelic z * k) * D.scalarAdelic (New.principalIdele a) := by rw [← hzk]
        _ = D.scalarAdelic z * D.scalarAdelic (New.principalIdele a) * 1 * k := by
            simp only [mul_one, mul_assoc]
            rw [hcent (New.principalIdele a) k]⟩
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hq : QuotientGroup.mk (s := quatCenterSubgroup D) x.out.1 =
        QuotientGroup.mk (s := quatCenterSubgroup D) y.out.1 := congrArg Subtype.val hxy
    rw [QuotientGroup.eq] at hq
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
    exact hq
  have : Finite (G ⧸ H) := @Finite.of_injective _ _ hfin_coset.to_subtype f hinj
  exact Nat.card_pos

variable [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- `galoisWeightMap σ k` intertwines `weightRep δ` with `weightRep (galoisCarrier D σ δ)`. -/
theorem galoisWeightMap_comp_weightRep (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ)
    (δ : (baseChangeQuat D L).Carrierˣ) :
    (galoisWeightMap σ k).comp ((baseChangeQuat D L).weightRep (QuatWeight.parallel k) δ) =
      ((baseChangeQuat D L).weightRep (QuatWeight.parallel k) (galoisCarrier D σ δ)).comp
        (galoisWeightMap σ k) :=
  stabAux_galoisWeightMap_comp_weightRep D σ k δ

/-- `galoisIntertwiner D σ k` preserves `DefiniteQuatFormsChar` for `σ`-stable open `K_L`. -/
theorem galoisIntertwiner_mem_formsChar (D : QuatAlg F) [IsGalois F L] {p : ℕ} (hp : 0 < p)
    (σ : L ≃ₐ[F] L) (hσ_pow : σ ^ p = 1) (k : ℕ)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_open : IsOpen (K_L : Set (baseChangeQuat D L).QuatAdelic))
    (hK_gal : ∀ g ∈ K_L, galoisAdelic D σ g ∈ K_L) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L)))) :
    galoisIntertwiner D σ k f ∈ DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L))) :=
  stabAux_galoisIntertwiner_mem_formsChar D hp σ hσ_pow k K_L hK_open hK_gal ω hf

/-- Commuting `galoisIntertwiner` past `H` inside `LinearMap.trace` on `V_L(ω_L)`. -/
theorem trace_comp_galoisIntertwiner_comm (D : QuatAlg F) [IsGalois F L] {p : ℕ} (hp : 0 < p)
    (σ : L ≃ₐ[F] L) (hσ_pow : σ ^ p = 1) (k : ℕ)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_open : IsOpen (K_L : Set (baseChangeQuat D L).QuatAdelic))
    (hK_gal : ∀ g ∈ K_L, galoisAdelic D σ g ∈ K_L) (ω : (New.𝔸f F)ˣ →* ℂˣ) :
    let V := DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L)))
    ∀ [Module.Finite ℂ V] (op_L : Module.End ℂ V)
      (H : Module.End ℂ (DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k))),
      (∀ f : V, (op_L f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)) =
        (galoisIntertwiner D σ k ∘ₗ H) f.1) →
      ∃ op_L' : Module.End ℂ V,
        (∀ f : V, (op_L' f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)) =
          (H ∘ₗ galoisIntertwiner D σ k) f.1) ∧
        LinearMap.trace ℂ V op_L = LinearMap.trace ℂ V op_L' :=
  stabAux_trace_comp_galoisIntertwiner_comm D hp σ hσ_pow k K_L hK_open hK_gal ω

end QuatOrbitalStab
end Lib.HilbertGalois.BaseChange
