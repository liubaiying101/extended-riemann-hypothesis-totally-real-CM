module

public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertGalois.Quaternion.DefiniteHecke
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Lib.HilbertGalois.Quaternion.FiniteRamification
import Lib.HilbertGalois.Quaternion.QuadraticCharacters
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# Embeddings of elliptic conjugacy classes into `D_{v₀}` (`ramFinPlaces = {v₀}`)

Provides:
- `IsEllipticAtPlace`: no roots of `X² - trd X + nrd` in `LocField v₀`,
- `isEllipticAtPlace_of_indef_noncentral`,
- `exists_indef_of_def_elliptic`: every `v₀`-elliptic non-central element of definite `D_inf`
  embeds into `D_{v₀}ˣ(F)` with matching `(trd, nrd)` when `D_{v₀}.ramFinPlaces = {v₀}`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `δ ∈ Dˣ(F)` is elliptic at `v₀` when its characteristic polynomial has no roots in `F_{v₀}`. -/
def IsEllipticAtPlace (D : QuatAlg F) (v₀ : New.FinPlace F) (δ : D.Carrierˣ) : Prop :=
  ∀ r₁ r₂ : New.LocField v₀,
    ¬ (algebraMap F (New.LocField v₀) (D.trd δ.val) = r₁ + r₂ ∧
       algebraMap F (New.LocField v₀) (D.nrd δ.val) = r₁ * r₂)

omit [IsTotallyReal F] in
lemma not_isSquare_disc_of_isEllipticAtPlace {D : QuatAlg F} {v₀ : New.FinPlace F}
    {δ : D.Carrierˣ} (hδ : IsEllipticAtPlace D v₀ δ) :
    ¬ IsSquare (algebraMap F (New.LocField v₀) ((D.trd δ.val ^ 2 - 4 * D.nrd δ.val) / 4)) := by
  rintro ⟨s, hs⟩
  let T : New.LocField v₀ := algebraMap F (New.LocField v₀) (D.trd δ.val)
  let N : New.LocField v₀ := algebraMap F (New.LocField v₀) (D.nrd δ.val)
  refine hδ (T / 2 + s) (T / 2 - s) ⟨by ring, ?_⟩
  have hs' : s * s = (T ^ 2 - 4 * N) / 4 := by
    simpa [T, N, map_div₀, map_sub, map_pow, map_mul, map_ofNat] using hs.symm
  calc algebraMap F (New.LocField v₀) (D.nrd δ.val) = N := rfl
    _ = T ^ 2 / 4 - (T ^ 2 - 4 * N) / 4 := by ring
    _ = (T / 2 + s) * (T / 2 - s) := by rw [← hs']; ring

omit [IsTotallyReal F] in
private lemma quatNrd_eq_zero_of_ram_div (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (q : D.atFinPlace v₀) (hq : quatNrd q = 0) : q = 0 := by
  by_contra hq0
  apply hram
  rw [QuatAlg.isSplitAtFinPlace_iff]
  let K := New.LocField v₀
  let a : K := algebraMap F K D.a; let b : K := algebraMap F K D.b
  have ha : a ≠ 0 := (map_ne_zero _).mpr D.ha; have hb : b ≠ 0 := (map_ne_zero _).mpr D.hb
  rcases q with ⟨q₀, q₁, q₂, q₃⟩
  have hn' : q₀ ^ 2 - a * q₁ ^ 2 = b * (q₂ ^ 2 - a * q₃ ^ 2) := by
    simp [quatNrd] at hq; linear_combination hq
  by_cases hden : q₂ ^ 2 - a * q₃ ^ 2 = 0
  · by_cases h1 : q₁ = 0
    · have h0 : q₀ = 0 := sq_eq_zero_iff.mp (by rw [h1, hden] at hn'; simpa using hn')
      have h3 : q₃ ≠ 0 := fun h3 ↦ hq0 (QuaternionAlgebra.ext h0 h1
        (sq_eq_zero_iff.mp (by rw [h3] at hden; simpa using hden)) h3)
      have hq2 : q₂ ^ 2 = a * q₃ ^ 2 := sub_eq_zero.mp hden
      exact ⟨q₂ / (a * q₃), 0, by
        change a * (q₂ / (a * q₃)) ^ 2 + b * 0 ^ 2 = 1
        rw [zero_pow two_ne_zero, mul_zero, add_zero, div_pow, mul_pow, hq2]
        field_simp [ha, h3]⟩
    · have hq0 : q₀ ^ 2 = a * q₁ ^ 2 := by linear_combination hn' + b * hden
      exact ⟨q₀ / (a * q₁), 0, by
        change a * (q₀ / (a * q₁)) ^ 2 + b * 0 ^ 2 = 1
        rw [zero_pow two_ne_zero, mul_zero, add_zero, div_pow, mul_pow, hq0]
        field_simp [ha, h1]⟩
  · set D0 := q₂ ^ 2 - a * q₃ ^ 2
    set c := (q₀ * q₂ - a * q₁ * q₃) / D0; set d := (q₁ * q₂ - q₀ * q₃) / D0
    have hcd : c ^ 2 - a * d ^ 2 = b := by
      dsimp [c, d]; field_simp [hden]; linear_combination (q₂ ^ 2 - a * q₃ ^ 2) * hn'
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd ↦ hb (by rw [hc, hd] at hcd; simp at hcd; exact hcd.symm)
      exact ⟨(1 + a) / (2 * a), (1 - a) / (2 * a * d), by
        field_simp [ha, hd]; rw [hc] at hcd; linear_combination -(1 - a) ^ 2 * hcd⟩
    · exact ⟨d / c, 1 / c, by field_simp [hc]; linear_combination -hcd⟩

omit [IsTotallyReal F] in
lemma isEllipticAtPlace_of_indef_noncentral (D_v₀ : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D_v₀.IsSplitAtFinPlace v₀) {δ : D_v₀.Carrierˣ} (hnc : δ ∉ D_v₀.centerUnits) :
    IsEllipticAtPlace D_v₀ v₀ δ := by
  rintro r₁ r₂ ⟨htr, hnrd⟩
  let δ_loc : D_v₀.atFinPlace v₀ := quatMap (algebraMap F (New.LocField v₀)) δ.val
  let x : D_v₀.atFinPlace v₀ :=
    δ_loc - algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) r₁
  have htr_loc : quatTrd δ_loc = algebraMap F (New.LocField v₀) (D_v₀.trd δ.val) := by
    simp [δ_loc, QuatAlg.trd, quatTrd, quatMap, map_ofNat]
  have hnrd_loc : quatNrd δ_loc = algebraMap F (New.LocField v₀) (D_v₀.nrd δ.val) := by
    simp [δ_loc, QuatAlg.nrd, quatNrd, quatMap]
  have hnx : quatNrd x = 0 := by
    have hx_nrd : quatNrd x = r₁ ^ 2 - quatTrd δ_loc * r₁ + quatNrd δ_loc := by
      rcases δ_loc with ⟨x₀, x₁, x₂, x₃⟩
      simp [x, quatNrd, quatTrd]; ring
    rw [hx_nrd, htr_loc, hnrd_loc, htr, hnrd]; ring
  have hx0 := quatNrd_eq_zero_of_ram_div D_v₀ v₀ hram x hnx
  have hinj : Function.Injective (algebraMap F (New.LocField v₀)) := RingHom.injective _
  have himI : δ.val.imI = 0 := hinj (by simpa [x, δ_loc, quatMap] using congrArg QuaternionAlgebra.imI hx0)
  have himJ : δ.val.imJ = 0 := hinj (by simpa [x, δ_loc, quatMap] using congrArg QuaternionAlgebra.imJ hx0)
  have himK : δ.val.imK = 0 := hinj (by simpa [x, δ_loc, quatMap] using congrArg QuaternionAlgebra.imK hx0)
  exact hnc ⟨Units.mk0 δ.val.re fun h0 ↦ δ.ne_zero (QuaternionAlgebra.ext h0 himI himJ himK),
    Units.ext (QuaternionAlgebra.ext rfl himI.symm himJ.symm himK.symm)⟩

lemma even_ramFinPlaces_of_isEmpty_real_type {K : Type} [Field K] [NumberField K]
    [Algebra K New.Ω] (hreal : IsEmpty (K →+* ℝ)) (D : QuatAlg K) :
    Even (Set.ncard D.ramFinPlaces) := by
  classical
  let Γ := Gal(New.Ω/K); let a := Units.mk0 D.a D.ha; let b := Units.mk0 D.b D.hb
  let ε : Multiplicative New.QZ := Multiplicative.ofAdd (New.QZ.ofZMod 2 1)
  have hε_ne : ε ≠ 1 := by
    change Multiplicative.ofAdd (New.QZ.ofZMod 2 1) ≠ Multiplicative.ofAdd 0
    rw [ne_eq, Multiplicative.ofAdd.injective.eq_iff, ← map_zero (New.QZ.ofZMod 2)]
    exact New.QZ.ofZMod_injective.ne (by decide)
  have hε2 : ε ^ 2 = 1 := by
    change Multiplicative.ofAdd (2 • New.QZ.ofZMod 2 1) = 1
    rw [← map_nsmul, show (2 • (1 : ZMod 2)) = 0 by decide, map_zero, ofAdd_zero]
  have h_pow_eq_one (n : ℕ) : ε ^ n = 1 ↔ Even n := by
    rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hε2, one_pow, one_mul, Nat.even_iff]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, hε_ne]
  have h_dichotomy {x : Multiplicative New.QZ} (hx : x ^ 2 = 1) : x = 1 ∨ x = ε := by
    obtain ⟨k, hk⟩ := New.QZ.exists_ofZMod (by rw [← _root_.toAdd_pow, hx, toAdd_one] : 2 • x.toAdd = 0)
    fin_cases k
    · exact Or.inl (Multiplicative.toAdd.injective (hk.symm.trans (map_zero (New.QZ.ofZMod 2))))
    · exact Or.inr (Multiplicative.toAdd.injective hk.symm)
  have hsq_lift (x : TopologicalAbelianization Γ) : New.QZChar.abelianLift (quadChar a) x ^ 2 = 1 := by
    rw [sq, ← MonoidHom.mul_apply, ← New.abelianLift_add_eq_mul, ← two_nsmul, two_nsmul_quadChar]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; rfl
  have h_fin_prod : New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) =
      ε ^ Set.ncard D.ramFinPlaces := by
    rw [New.abelianLift_artinMap_eq_finprod]
    let f : New.FinPlace K → Multiplicative New.QZ := fun v ↦
      New.QZChar.abelianLift (quadChar a) (New.artinAt Γ v (New.ideleAt v (New.principalIdele b)))
    have hf_supp : Function.mulSupport f = D.ramFinPlaces := by
      ext v; exact (abelianLift_artinAt_quadChar_eq_one_iff D v).not
    have hf_val (v : New.FinPlace K) (hv : v ∈ D.ramFinPlaces) : f v = ε :=
      (h_dichotomy (hsq_lift _)).resolve_left ((abelianLift_artinAt_quadChar_eq_one_iff D v).not.mpr hv)
    have hfin := D.finite_ramFinPlaces
    rw [finprod_eq_prod_of_mulSupport_subset f (by rw [hf_supp, Set.Finite.coe_toFinset hfin]),
      Finset.prod_congr rfl fun v hv ↦ hf_val v (hfin.mem_toFinset.mp hv), Finset.prod_const,
      Set.ncard_eq_toFinset_card _ hfin]
  let y₀ := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω (D.b⁻¹)) two_pos).choose
  have hy₀ : y₀ ^ 2 = algebraMap K New.Ω (D.b⁻¹) :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω (D.b⁻¹)) two_pos).choose_spec
  let U : OpenSubgroup Γ :=
    ⟨MulAction.stabilizer Γ y₀, (inferInstance : New.IsProGalois Γ K New.Ω).isOpen_stabilizer y₀⟩
  have hU : ∀ c : Γ, New.IsComplexConj c → c ∈ U := fun c ⟨j, hj⟩ ↦
    False.elim (hreal.false (New.Cohomology.isReal_comp_algebraMap hj).embedding)
  let H : Subgroup Γ := U.toSubgroup
  have : IsClosed (H : Set Γ) := U.isClosed
  let L := New.fixedFieldOf H; let χL := New.QZChar.comap (New.subgroupIncl H) (quadChar a)
  let α := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hα : α ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  have h_one : New.QZChar.abelianLift (quadChar a) (New.artinMap Γ (New.principalIdele b)) = 1 := by
    refine New.artin_reciprocity U hU ?_
    change New.cyclicClass New.unitsRep χL
      (New.DiscreteUnits.ofBase H New.Ω (Additive.ofMul (b.map (algebraMap K L).toMonoidHom))) = 0
    refine (cyclicClass_eq_zero_iff_conic (G := H) (K := L) (E := New.Ω) (χ := χL)
      (a := a.map (algebraMap K L).toMonoidHom) hα (fun u ↦ quadChar_apply_eq_zero_iff a hα u.1)
      (b.map (algebraMap K L).toMonoidHom)).mpr ⟨0, ⟨y₀, fun u ↦ u.property⟩, ?_⟩
    apply Subtype.ext
    change algebraMap K New.Ω D.a * (0 : New.Ω) ^ 2 + algebraMap K New.Ω D.b * y₀ ^ 2 = 1
    rw [hy₀, zero_pow two_ne_zero, mul_zero, zero_add, ← map_mul, mul_inv_cancel₀ D.hb, map_one]
  exact (h_pow_eq_one _).mp (h_fin_prod.symm.trans h_one)

private lemma locMap_surjective_of_ef_one {F₀ L₀ : Type} [Field F₀] [NumberField F₀]
    [Field L₀] [NumberField L₀] [Algebra F₀ L₀] (v₀ : New.FinPlace F₀) (w : New.FinPlace L₀)
    (hw : w.below F₀ = v₀) (he1 : w.asIdeal.ramificationIdx (𝓞 F₀) = 1)
    (hf1 : w.asIdeal.inertiaDeg (𝓞 F₀) = 1) :
    Function.Surjective (New.locMap (algebraMap F₀ L₀) hw) := by
  let ι : New.LocField v₀ →+* New.LocField w := New.locMap (algebraMap F₀ L₀) hw
  have hι_v (x : New.LocField v₀) : Valued.v (ι x) = Valued.v x := by
    have : w.asIdeal.LiesOver v₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    have he_eq : v₀.asIdeal.ramificationIdx' w.asIdeal = 1 :=
      (Ideal.ramificationIdx'_eq_ramificationIdx v₀.asIdeal w.asIdeal v₀.ne_bot).trans he1
    have hpow := HeightOneSpectrum.valued_adicCompletionExtension F₀ L₀ v₀ w x
    have hv_eq : Valued.v (ι x) = Valued.v x ^ (v₀.asIdeal.ramificationIdx' w.asIdeal) := by
      have h_alg := IsDedekindDomain.HeightOneSpectrum.eq_adicCompletionExtension_of_continuous
        F₀ L₀ v₀ w (New.continuous_locMap (algebraMap F₀ L₀) hw) (fun z ↦ New.locMap_algebraMap _ hw z)
      exact (congrFun (congrArg DFunLike.coe h_alg) x).symm ▸ hpow
    rw [hv_eq, he_eq, pow_one]
  have hres_surj (r : New.ResField w) : ∃ c : New.LocInt v₀,
      IsLocalRing.residue (New.LocInt w) ⟨ι c.1, New.mem_LocInt.mpr
        (by rw [hι_v]; exact New.mem_LocInt.mp c.2)⟩ = r := by
    let ι_int : New.LocInt v₀ →+* New.LocInt w :=
      { toFun := fun c ↦ ⟨ι c.1, New.mem_LocInt.mpr (by rw [hι_v]; exact New.mem_LocInt.mp c.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    let φ_int : New.LocInt v₀ →+* New.ResField w := (IsLocalRing.residue (New.LocInt w)).comp ι_int
    have hker : IsLocalRing.maximalIdeal (New.LocInt v₀) ≤ RingHom.ker φ_int := fun c hc ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal]
      rw [IsLocalRing.mem_maximalIdeal] at hc
      rintro ⟨u, hu⟩
      apply hc
      have h1 : Valued.v (ι c.1) * Valued.v (u.inv.1 : New.LocField w) = 1 := by
        rw [← map_mul]
        exact (congrArg (fun t : New.LocInt w ↦ Valued.v (t : New.LocField w))
          (show ι_int c * u.inv = 1 by rw [← hu]; exact u.val_inv)).trans (by simp)
      have hc1 : Valued.v c.1 = 1 := le_antisymm (New.mem_LocInt.mp c.2) (by
        by_contra! hlt
        exact (calc Valued.v (ι c.1) * Valued.v (u.inv.1 : New.LocField w)
            ≤ Valued.v (ι c.1) * 1 := mul_le_mul_of_nonneg_left (New.mem_LocInt.mp u.inv.2) bot_le
          _ < 1 := by rwa [mul_one, hι_v]).ne h1)
      have hc0 : (c : New.LocField v₀) ≠ 0 := Valued.v.zero_iff.not.mp (hc1 ▸ one_ne_zero)
      exact isUnit_iff_exists_inv.mpr ⟨⟨c.1⁻¹, New.mem_LocInt.mpr (by simp [hc1])⟩,
        Subtype.ext (mul_inv_cancel₀ hc0)⟩
    let φ_res : New.ResField v₀ →+* New.ResField w := Ideal.Quotient.lift _ φ_int hker
    have : w.asIdeal.LiesOver v₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    have _ := Fintype.ofFinite (New.ResField v₀); have _ := Fintype.ofFinite (New.ResField w)
    have hcard : Fintype.card (New.ResField v₀) = Fintype.card (New.ResField w) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, New.card_ResField, New.card_ResField]
      dsimp [New.FinPlace.q]
      rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal w.asIdeal, hf1, pow_one]
    have hsurj : Function.Surjective φ_res :=
      ((Fintype.bijective_iff_injective_and_card φ_res).mpr ⟨φ_res.injective, hcard⟩).2
    obtain ⟨r₀, rfl⟩ := hsurj r
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r₀
    exact ⟨c, rfl⟩
  let ϖ : New.LocField v₀ := (New.uniformizer v₀ : New.LocField v₀)
  have hϖ_ne : ϖ ≠ 0 := (New.uniformizer v₀).ne_zero
  have hϖ_v : Valued.v ϖ = WithZero.exp (-1 : ℤ) := New.v_uniformizer v₀
  have hsurj_int (y : New.LocInt w) : ∃ x : New.LocField v₀, ι x = y.1 := by
    let step : ∀ n : ℕ, {a : New.LocField v₀ // Valued.v (y.1 - ι a) ≤ WithZero.exp (-(n : ℤ))} :=
      Nat.rec ⟨0, by simpa using New.mem_LocInt.mp y.2⟩ fun n ⟨a, ha⟩ ↦ by
        let u_val : New.LocField w := (y.1 - ι a) / ι (ϖ ^ n)
        have hu_mem : u_val ∈ New.LocInt w := by
          rw [New.mem_LocInt, Valuation.map_div]
          simp only [map_pow, hι_v, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
          exact div_le_one_of_le₀ ha bot_le
        have hex := hres_surj (IsLocalRing.residue (New.LocInt w) ⟨u_val, hu_mem⟩)
        let c := Classical.choose hex
        have hc := Classical.choose_spec hex
        refine ⟨a + ϖ ^ n * c.1, ?_⟩
        have hlt : Valued.v (u_val - ι c.1) < 1 :=
          (New.residue_eq_iff_valuation_sub_lt_one (v := Valued.v (R := New.LocField w))).mp hc.symm
        have hle1 : Valued.v (u_val - ι c.1) ≤ WithZero.exp (-1 : ℤ) := by
          rcases eq_or_ne (Valued.v (u_val - ι c.1)) 0 with h0 | hne
          · rw [h0]; exact bot_le
          · rw [← WithZero.exp_log hne] at hlt ⊢
            exact WithZero.exp_le_exp.mpr (Int.le_sub_one_of_lt (WithZero.exp_lt_exp.mp (by simpa using hlt)))
        have hdiff : y.1 - ι (a + ϖ ^ n * c.1) = ι (ϖ ^ n) * (u_val - ι c.1) := by
          have hpow_ne : ι (ϖ ^ n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ((map_ne_zero ι).mpr hϖ_ne)
          dsimp [u_val]; rw [map_add, map_mul]; field_simp [hpow_ne]; ring
        rw [hdiff, map_mul]
        simp only [map_pow, hι_v, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
        calc WithZero.exp (-(n : ℤ)) * Valued.v (u_val - ι c.1)
            ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (-1 : ℤ) := mul_le_mul_of_nonneg_left hle1 bot_le
          _ = WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; push_cast; ring
    have hcauchy : CauchySeq (fun n ↦ (step n).1) := by
      rw [cauchySeq_iff]
      intro s hs
      obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity (New.LocField v₀) _).mem_iff.mp hs
      have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 :=
        (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
      let k : ℤ := WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
      refine ⟨k.natAbs + 1, fun m hm n hn ↦ hγ ?_⟩
      change Valued.v.restrict ((step n).1 - (step m).1) < γ.val
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hsub : Valued.v ((step n).1 - (step m).1) = Valued.v (ι ((step n).1 - (step m).1)) := (hι_v _).symm
      rw [hsub, map_sub, show ι (step n).1 - ι (step m).1 = (y.1 - ι (step m).1) - (y.1 - ι (step n).1) by ring]
      have hm_lt : WithZero.exp (-(m : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
        rw [← WithZero.exp_log hγ_ne]; exact WithZero.exp_lt_exp.mpr (by omega)
      have hn_lt : WithZero.exp (-(n : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
        rw [← WithZero.exp_log hγ_ne]; exact WithZero.exp_lt_exp.mpr (by omega)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt
        (lt_of_le_of_lt (step m).2 hm_lt) (lt_of_le_of_lt (step n).2 hn_lt))
    obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
    refine ⟨x, ?_⟩
    have hι_lim : Filter.Tendsto (fun n ↦ ι (step n).1) Filter.atTop (nhds (ι x)) :=
      (New.continuous_locMap (algebraMap F₀ L₀) hw).continuousAt.tendsto.comp hx
    have hy_lim : Filter.Tendsto (fun n ↦ ι (step n).1) Filter.atTop (nhds y.1) := by
      rw [← tendsto_sub_nhds_zero_iff, (Valued.hasBasis_nhds_zero (New.LocField w) _).tendsto_right_iff]
      intro γ _
      have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 :=
        (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
      let k : ℤ := WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
      refine Filter.eventually_atTop.mpr ⟨k.natAbs + 1, fun n hn ↦ ?_⟩
      change Valued.v.restrict (ι (step n).1 - y.1) < γ.val
      rw [Valuation.restrict_lt_iff_lt_embedding, Valuation.map_sub_swap]
      have hn_lt : WithZero.exp (-(n : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
        rw [← WithZero.exp_log hγ_ne]; exact WithZero.exp_lt_exp.mpr (by omega)
      exact lt_of_le_of_lt (step n).2 hn_lt
    exact tendsto_nhds_unique hι_lim hy_lim
  intro z
  have hpow_z : ∃ k : ℕ, Valued.v (ι (ϖ ^ k) * z) ≤ 1 := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · let kz : ℤ := WithZero.log (Valued.v z)
      have hkz : Valued.v z = WithZero.exp kz := (WithZero.exp_log (Valued.v.ne_zero_iff.mpr hz)).symm
      refine ⟨kz.natAbs, ?_⟩
      rw [map_mul]
      simp only [map_pow, hι_v, hϖ_v, hkz, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one,
        ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
  obtain ⟨k, hk⟩ := hpow_z
  obtain ⟨x, hx⟩ := hsurj_int ⟨_, New.mem_LocInt.mpr hk⟩
  refine ⟨x / ϖ ^ k, ?_⟩
  have hpow_ne : ι (ϖ ^ k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ((map_ne_zero ι).mpr hϖ_ne)
  rw [map_div₀, hx]
  exact mul_div_cancel_left₀ z hpow_ne

lemma ncard_primesOver_le_one_of_not_isSquare_loc {F₀ : Type} [Field F₀] [NumberField F₀]
    (v₀ : New.FinPlace F₀) {d : F₀} [Fact (¬ IsSquare d)] (_hd_sq : ¬ IsSquare d)
    (hd_loc : ¬ IsSquare (algebraMap F₀ (New.LocField v₀) d)) :
    {w : New.FinPlace (QuadraticAlgebra F₀ d 0) | w.below F₀ = v₀}.ncard ≤ 1 := by
  classical
  let L₀ := QuadraticAlgebra F₀ d 0
  have : NumberField L₀ := NumberField.of_module_finite F₀ _
  let e_primes : {w : New.FinPlace L₀ | w.below F₀ = v₀} ≃ v₀.asIdeal.primesOver (𝓞 L₀) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w.asIdeal, w.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
      invFun := fun Q ↦ ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot Q.1⟩,
        HeightOneSpectrum.ext Q.2.2.over.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  by_contra! hgt
  have hfin_rk : Module.finrank (𝓞 F₀) (𝓞 L₀) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 F₀) F₀ (𝓞 L₀) L₀, QuadraticAlgebra.finrank_eq_two d 0]
  have hsum : ∑ Q : v₀.asIdeal.primesOver (𝓞 L₀),
      Q.val.ramificationIdx (𝓞 F₀) * Q.val.inertiaDeg (𝓞 F₀) = 2 := by
    simpa [hfin_rk] using Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 F₀) (S := 𝓞 L₀) (p := v₀.asIdeal)
  have hpos : ∀ Q : v₀.asIdeal.primesOver (𝓞 L₀),
      1 ≤ Q.val.ramificationIdx (𝓞 F₀) ∧ 1 ≤ Q.val.inertiaDeg (𝓞 F₀) := fun Q ↦ by
    have := Q.2.1; have := Q.2.2
    exact ⟨Q.val.ramificationIdx_pos_of_isDedekindDomain (R := 𝓞 F₀) (p := v₀.asIdeal)
      (Ideal.map_ne_bot_of_ne_bot v₀.ne_bot), Q.val.inertiaDeg_pos (𝓞 F₀)⟩
  have hcard_ge : 2 ≤ Fintype.card (v₀.asIdeal.primesOver (𝓞 L₀)) := by
    have hfin_set : {w : New.FinPlace L₀ | w.below F₀ = v₀}.Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv _ e_primes.symm)
    let _ := hfin_set.fintype
    have hnc : {w : New.FinPlace L₀ | w.below F₀ = v₀}.ncard =
        Fintype.card (v₀.asIdeal.primesOver (𝓞 L₀)) := by
      rw [Set.ncard_eq_toFinset_card _ hfin_set, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ e_primes ⟨x.1, hfin_set.mem_toFinset.mp x.2⟩
          invFun := fun y ↦ ⟨(e_primes.symm y).1, hfin_set.mem_toFinset.mpr (e_primes.symm y).2⟩
          left_inv := fun _ ↦ Subtype.ext (HeightOneSpectrum.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
    exact hnc ▸ hgt
  obtain ⟨Q₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (v₀.asIdeal.primesOver (𝓞 L₀)))
  have hQ₀_ef : Q₀.val.ramificationIdx (𝓞 F₀) = 1 ∧ Q₀.val.inertiaDeg (𝓞 F₀) = 1 := by
    have hrest : Fintype.card (v₀.asIdeal.primesOver (𝓞 L₀)) - 1 ≤
        ∑ Q ∈ Finset.univ.erase Q₀, Q.val.ramificationIdx (𝓞 F₀) * Q.val.inertiaDeg (𝓞 F₀) := by
      have hge1 : ∀ Q ∈ Finset.univ.erase Q₀,
          1 ≤ Q.val.ramificationIdx (𝓞 F₀) * Q.val.inertiaDeg (𝓞 F₀) := fun Q _ ↦
        Nat.mul_pos (hpos Q).1 (hpos Q).2
      simpa using Finset.card_nsmul_le_sum (Finset.univ.erase Q₀) _ 1 fun Q hQ ↦ hge1 Q hQ
    have hsum' := Finset.add_sum_erase Finset.univ
      (fun Q : v₀.asIdeal.primesOver (𝓞 L₀) ↦ Q.val.ramificationIdx (𝓞 F₀) * Q.val.inertiaDeg (𝓞 F₀))
      (Finset.mem_univ Q₀)
    have hQ₀_pos := hpos Q₀
    have hQ₀_mul : 1 ≤ Q₀.val.ramificationIdx (𝓞 F₀) * Q₀.val.inertiaDeg (𝓞 F₀) :=
      Nat.mul_pos hQ₀_pos.1 hQ₀_pos.2
    have he1 : Q₀.val.ramificationIdx (𝓞 F₀) * Q₀.val.inertiaDeg (𝓞 F₀) = 1 := by omega
    exact ⟨Nat.eq_one_of_mul_eq_one_right he1, Nat.eq_one_of_mul_eq_one_left he1⟩
  let w : New.FinPlace L₀ := ⟨Q₀.1, Q₀.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot Q₀.1⟩
  have hw_below : w.below F₀ = v₀ := HeightOneSpectrum.ext Q₀.2.2.over.symm
  obtain ⟨s, hs⟩ := locMap_surjective_of_ef_one v₀ w hw_below hQ₀_ef.1 hQ₀_ef.2
    (algebraMap L₀ (New.LocField w) QuadraticAlgebra.omega)
  refine hd_loc ⟨s, ?_⟩
  apply (RingHom.injective (New.locMap (algebraMap F₀ L₀) hw_below))
  rw [New.locMap_algebraMap, map_mul, hs, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp [Algebra.algebraMap_eq_smul_one]

end Lib.HilbertGalois.SJL
