module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RamHeckeDecomp
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma card_localIntGL_quot_ramBase {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    Nat.card (New.localIntGL (Fin 2) (w.below F) ⧸
      (localRamBaseSubgroup (w.below F)).subgroupOf (New.localIntGL (Fin 2) (w.below F))) =
      4 * ((w.below F).q + 1) := by
  let v := w.below F
  let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v
  let K_ram := localRamBaseSubgroup v
  have h1 : K_ram.subgroupOf K_v ≤ I_v.subgroupOf K_v := fun _ hx ↦
    localRamBaseSubgroup_le_localIwahori v hx
  let iso : I_v.subgroupOf K_v ≃* I_v :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, localIwahori_le_localIntGL v x.2⟩, x.2⟩
      left_inv := fun x ↦ rfl
      right_inv := fun x ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcomap : (K_ram.subgroupOf I_v).comap iso.toMonoidHom =
      (K_ram.subgroupOf K_v).subgroupOf (I_v.subgroupOf K_v) := by
    ext x; rfl
  have e_sub : (I_v.subgroupOf K_v) ⧸ (K_ram.subgroupOf K_v).subgroupOf (I_v.subgroupOf K_v) ≃
      I_v ⧸ K_ram.subgroupOf I_v := by
    rw [← hcomap]
    exact quotientComapEquiv iso.toMonoidHom iso.surjective (K_ram.subgroupOf I_v)
  have ht := quotientTowerEquiv (K_ram.subgroupOf K_v) (I_v.subgroupOf K_v) h1
  rw [← Nat.card_congr ht, Nat.card_prod, Nat.card_congr e_sub,
    card_localIwahori_quot_ramBase hd8 w hram, card_localIntGL_quot_localIwahori v, mul_comm]

lemma localQuadCharVal_eq_mul_of_sub_lt {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {x y z : New.LocField (w.below F)}
    (hx : Valued.v x = 1) (hy : Valued.v y = 1) (hlt : Valued.v (z - x * y) < 1) :
    localQuadCharVal F d w hwσ z =
      localQuadCharVal F d w hwσ x * localQuadCharVal F d w hwσ y := by
  have hx_ne : x ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hx]; exact one_ne_zero)
  have hy_ne : y ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hy]; exact one_ne_zero)
  have hxy_v : Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, mul_one]
  have hz_v : Valued.v z = 1 := by
    rw [show z = x * y + (z - x * y) by ring,
      Valued.v.map_add_of_distinct_val (by rw [hxy_v]; exact hlt.ne'), hxy_v]
    exact max_eq_left hlt.le
  have hz_ne : z ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hz_v]; exact one_ne_zero)
  let uz := Units.mk0 z hz_ne
  let ux := Units.mk0 x hx_ne
  let uy := Units.mk0 y hy_ne
  have hq : uz = ux * uy * (uz * (ux * uy)⁻¹) := Units.ext (by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, uz, ux, uy, Units.val_mk0]
    field_simp [hx_ne, hy_ne])
  have h1_lt : Valued.v ((uz * (ux * uy)⁻¹ : (New.LocField (w.below F))ˣ).1 - 1) < 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul]
    change Valued.v (z * (x * y)⁻¹ - 1) < 1
    rw [show z * (x * y)⁻¹ - 1 = (z - x * y) * (x * y)⁻¹ by field_simp [hx_ne, hy_ne],
      map_mul, map_inv₀, hxy_v, inv_one, mul_one]
    exact hlt
  have h1 := localQuadChar_one_add_lt hd hd8 hσ w hwσ hram h1_lt
  rw [show localQuadCharVal F d w hwσ z = localQuadChar F d w hwσ uz by simp [localQuadCharVal, hz_ne, uz],
    show localQuadCharVal F d w hwσ x = localQuadChar F d w hwσ ux by simp [localQuadCharVal, hx_ne, ux],
    show localQuadCharVal F d w hwσ y = localQuadChar F d w hwσ uy by simp [localQuadCharVal, hy_ne, uy]]
  conv_lhs => rw [hq]
  rw [localQuadChar_mul hd hd8 hσ w hwσ hram, localQuadChar_mul hd hd8 hσ w hwσ hram, h1, mul_one]

lemma localIwahori_diag_v_eq_one {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} {u : GL (Fin 2) (New.LocField v)} (hu : u ∈ localIwahori v) :
    Valued.v (u.1 0 0) = 1 ∧ Valued.v (u.1 1 1) = 1 ∧ Valued.v (u.1 1 0) < 1 ∧
      ∀ i j, Valued.v (u.1 i j) ≤ 1 := by
  obtain ⟨huK, h10⟩ := (mem_localIwahori_iff v u).mp hu
  obtain ⟨u₀, hu₀⟩ := huK
  have hent : ∀ i j, Valued.v (u.1 i j) ≤ 1 := fun i j ↦ by
    rw [← hu₀]; exact (u₀.1 i j).2
  have hdet_u : Valued.v (u.det : New.LocField v) = 1 := by
    have hmul : (u₀.det.1 : New.LocField v) * (u₀.det⁻¹.1 : New.LocField v) = 1 := by
      have h := congrArg (algebraMap (New.LocInt v) (New.LocField v)) u₀.det.mul_inv
      simpa [map_mul, map_one] using h
    have hle1 : Valued.v (u₀.det.1 : New.LocField v) ≤ 1 := u₀.det.1.2
    have hle2 : Valued.v (u₀.det⁻¹.1 : New.LocField v) ≤ 1 := u₀.det⁻¹.1.2
    have hprod : Valued.v (u₀.det.1 : New.LocField v) *
        Valued.v (u₀.det⁻¹.1 : New.LocField v) = 1 := by rw [← map_mul, hmul, map_one]
    have hge1 : 1 ≤ Valued.v (u₀.det.1 : New.LocField v) := by
      by_contra! hlt
      have : Valued.v (u₀.det.1 : New.LocField v) * Valued.v (u₀.det⁻¹.1 : New.LocField v) < 1 :=
        (mul_le_mul_of_nonneg_left hle2 zero_le).trans_lt (by simpa using hlt)
      exact this.ne hprod
    have hdet_eq : (u.det : New.LocField v) = (u₀.det.1 : New.LocField v) := by
      rw [← hu₀]
      change (Matrix.map u₀.1 (algebraMap (New.LocInt v) (New.LocField v))).det = _
      simp [Matrix.det_fin_two]
    rw [hdet_eq]
    exact le_antisymm hle1 hge1
  have hdet : Valued.v (u.1 0 0 * u.1 1 1 - u.1 0 1 * u.1 1 0) = 1 := by
    rw [← Matrix.det_fin_two u.1]
    exact hdet_u
  have h01_10 : Valued.v (u.1 0 1 * u.1 1 0) < 1 := by
    rw [map_mul]
    calc Valued.v (u.1 0 1) * Valued.v (u.1 1 0) ≤ 1 * Valued.v (u.1 1 0) :=
          mul_le_mul_of_nonneg_right (hent 0 1) zero_le
      _ = Valued.v (u.1 1 0) := one_mul _
      _ < 1 := h10
  have h00_11 : Valued.v (u.1 0 0 * u.1 1 1) = 1 := by
    have hneq : Valued.v (u.1 0 0 * u.1 1 1 - u.1 0 1 * u.1 1 0) ≠
        Valued.v (u.1 0 1 * u.1 1 0) := by rw [hdet]; exact h01_10.ne'
    rw [show u.1 0 0 * u.1 1 1 =
        (u.1 0 0 * u.1 1 1 - u.1 0 1 * u.1 1 0) + u.1 0 1 * u.1 1 0 by ring,
      Valued.v.map_add_of_distinct_val hneq, hdet]
    exact max_eq_left h01_10.le
  rw [map_mul] at h00_11
  have h00 : Valued.v (u.1 0 0) = 1 := le_antisymm (hent 0 0) (not_lt.mp fun hlt ↦ by
    have hlt' : Valued.v (u.1 0 0) * Valued.v (u.1 1 1) < 1 := by
      calc Valued.v (u.1 0 0) * Valued.v (u.1 1 1) ≤ Valued.v (u.1 0 0) * 1 :=
            mul_le_mul_of_nonneg_left (hent 1 1) zero_le
        _ < 1 := by simpa using hlt
    exact hlt'.ne h00_11)
  have h11 : Valued.v (u.1 1 1) = 1 := by
    rw [h00, one_mul] at h00_11; exact h00_11
  exact ⟨h00, h11, h10, hent⟩

lemma localQuadCharVal_iwahori_mul {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {u₁ u₂ : GL (Fin 2) (New.LocField (w.below F))}
    (h₁ : u₁ ∈ localIwahori (w.below F)) (h₂ : u₂ ∈ localIwahori (w.below F)) :
    localQuadCharVal F d w hwσ ((u₁ * u₂).1 0 0) =
      localQuadCharVal F d w hwσ (u₁.1 0 0) * localQuadCharVal F d w hwσ (u₂.1 0 0) := by
  have hu₁ := localIwahori_diag_v_eq_one h₁
  have hu₂ := localIwahori_diag_v_eq_one h₂
  have hsub : Valued.v ((u₁ * u₂).1 0 0 - u₁.1 0 0 * u₂.1 0 0) < 1 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_left, map_mul]
    calc Valued.v (u₁.1 0 1) * Valued.v (u₂.1 1 0) ≤ 1 * Valued.v (u₂.1 1 0) :=
          mul_le_mul_of_nonneg_right (hu₁.2.2.2 0 1) zero_le
      _ < 1 := by simpa using hu₂.2.2.1
  exact localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hu₁.1 hu₂.1 hsub

lemma localQuadCharVal_iwahori_det {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {u : GL (Fin 2) (New.LocField (w.below F))} (hu : u ∈ localIwahori (w.below F)) :
    localQuadChar F d w hwσ u.det =
      localQuadCharVal F d w hwσ (u.1 0 0) * localQuadCharVal F d w hwσ (u.1 1 1) := by
  have hI := localIwahori_diag_v_eq_one hu
  have hsub : Valued.v ((u.det : New.LocField (w.below F)) - u.1 0 0 * u.1 1 1) < 1 := by
    change Valued.v (u.1.det - u.1 0 0 * u.1 1 1) < 1
    rw [Matrix.det_fin_two, sub_sub_cancel_left, Valuation.map_neg, map_mul]
    calc Valued.v (u.1 0 1) * Valued.v (u.1 1 0) ≤ 1 * Valued.v (u.1 1 0) :=
          mul_le_mul_of_nonneg_right (hI.2.2.2 0 1) zero_le
      _ < 1 := by simpa using hI.2.2.1
  rw [← localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hI.1 hI.2.1 hsub]
  simp only [localQuadCharVal]
  split_ifs with h
  · exact (u.det.ne_zero h).elim
  · congr 1; exact Units.ext rfl

lemma localQuadCharVal_ramBase {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {k : GL (Fin 2) (New.LocField (w.below F))} (hk : k ∈ localRamBaseSubgroup (w.below F)) :
    localQuadCharVal F d w hwσ (k.1 0 0) = 1 ∧
      localQuadCharVal F d w hwσ (k.1 1 1) = 1 ∧
      localQuadChar F d w hwσ k.det = 1 := by
  let v := w.below F
  obtain ⟨k₀, hk₀, rfl⟩ := hk
  let km := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) k₀
  have hI := localIwahori_diag_v_eq_one
    ((localRamBaseSubgroup_le_localIwahori v) ⟨k₀, hk₀, rfl⟩)
  have h00_v : Valued.v (km.1 0 0) = 1 := hI.1
  have h11_v : Valued.v (km.1 1 1) = 1 := hI.2.1
  have hsq00 : localQuadCharVal F d w hwσ (km.1 0 0) = 1 := by
    have hk00 : km.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00_v]; exact one_ne_zero)
    simp only [localQuadCharVal, hk00, ↓reduceDIte]
    rw [localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram _ h00_v]
    obtain ⟨u, hu⟩ := hk₀.2.1
    refine ⟨u.1, ?_⟩
    change IsLocalRing.residue (New.LocInt v) (k₀.1 0 0) = u.1 * u.1
    rw [← sq]; exact hu
  have hsq11 : localQuadCharVal F d w hwσ (km.1 1 1) = 1 := by
    have hk11 : km.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h11_v]; exact one_ne_zero)
    simp only [localQuadCharVal, hk11, ↓reduceDIte]
    rw [localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram _ h11_v]
    obtain ⟨u, hu⟩ := hk₀.2.2
    refine ⟨u.1, ?_⟩
    change IsLocalRing.residue (New.LocInt v) (k₀.1 1 1) = u.1 * u.1
    rw [← sq]; exact hu
  refine ⟨hsq00, hsq11, ?_⟩
  rw [localQuadCharVal_iwahori_det hd hd8 hσ w hwσ hram
    (localRamBaseSubgroup_le_localIwahori v ⟨k₀, hk₀, rfl⟩), hsq00, hsq11, mul_one]

lemma sum_coset_eq_zero_of_sign {G : Type*} [Group G] (U K : Subgroup G)
    [Fintype (U ⧸ K.subgroupOf U)] (f : G → ℂ)
    (hf_inv : ∀ u ∈ U, ∀ k ∈ K, f (u * k) = f u)
    (l : U) (hf_neg : ∀ u ∈ U, f (l.1 * u) = -f u) :
    ∑ q : U ⧸ K.subgroupOf U, f q.out.1 = 0 := by
  let S := ∑ q : U ⧸ K.subgroupOf U, f q.out.1
  let e : U ⧸ K.subgroupOf U ≃ U ⧸ K.subgroupOf U :=
    { toFun := Quotient.lift (fun u : U ↦ QuotientGroup.mk (l * u)) fun u₁ u₂ h ↦
        QuotientGroup.eq.mpr (by
          have h12 : u₁⁻¹ * u₂ ∈ K.subgroupOf U :=
            (QuotientGroup.leftRel_apply (s := K.subgroupOf U)).mp h
          change (l * u₁)⁻¹ * (l * u₂) ∈ K.subgroupOf U
          simpa [mul_assoc] using h12)
      invFun := Quotient.lift (fun u : U ↦ QuotientGroup.mk (l⁻¹ * u)) fun u₁ u₂ h ↦
        QuotientGroup.eq.mpr (by
          have h12 : u₁⁻¹ * u₂ ∈ K.subgroupOf U :=
            (QuotientGroup.leftRel_apply (s := K.subgroupOf U)).mp h
          change (l⁻¹ * u₁)⁻¹ * (l⁻¹ * u₂) ∈ K.subgroupOf U
          simpa [mul_assoc] using h12)
      left_inv := Quotient.ind fun u ↦ by
        change QuotientGroup.mk (l⁻¹ * (l * u)) = QuotientGroup.mk u
        simp
      right_inv := Quotient.ind fun u ↦ by
        change QuotientGroup.mk (l * (l⁻¹ * u)) = QuotientGroup.mk u
        simp }
  have hS : S = -S := by
    calc S = ∑ q : U ⧸ K.subgroupOf U, f (e q).out.1 := (Equiv.sum_comp e fun q ↦ f q.out.1).symm
      _ = ∑ q : U ⧸ K.subgroupOf U, f (l.1 * q.out.1) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have heq : e q = QuotientGroup.mk (l * q.out) := by
            conv_lhs => rw [← Quotient.out_eq' q]
            rfl
          have hk : (l * q.out)⁻¹ * (e q).out ∈ K.subgroupOf U :=
            QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e q)).symm)
          have hk' : (e q).out.1 = l.1 * q.out.1 * ((l * q.out)⁻¹ * (e q).out).1 := by
            simp [mul_assoc]
          rw [hk']
          exact hf_inv (l.1 * q.out.1) (U.mul_mem l.2 q.out.2) _ hk
      _ = ∑ q : U ⧸ K.subgroupOf U, -f q.out.1 :=
          Finset.sum_congr rfl fun q _ ↦ hf_neg q.out.1 q.out.2
      _ = -S := by simp only [Finset.sum_neg_distrib]; rfl
  linear_combination hS / 2

lemma vanishing_coset_sums {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let K_ram := localRamBaseSubgroup v
    (∀ [Fintype (K_v ⧸ K_ram.subgroupOf K_v)],
      ∑ u : K_v ⧸ K_ram.subgroupOf K_v, localQuadChar F d w hwσ u.out.1.det = 0) ∧
    (∀ [Fintype (I_v ⧸ K_ram.subgroupOf I_v)],
      ∑ u : I_v ⧸ K_ram.subgroupOf I_v, localQuadCharVal F d w hwσ (u.out.1.1 0 0) = 0) ∧
    (∀ [Fintype (I_v ⧸ K_ram.subgroupOf I_v)],
      ∑ u : I_v ⧸ K_ram.subgroupOf I_v,
        localQuadChar F d w hwσ u.out.1.det * localQuadCharVal F d w hwσ (u.out.1.1 0 0) = 0) := by
  intro v K_v I_v K_ram
  obtain ⟨u_ns, hu_v, hu_neg⟩ := localQuadChar_ne_one_exists hd hd8 hσ w hwσ hram
  let u₀ : New.LocInt v := ⟨u_ns.1, hu_v.le⟩
  let u_inv : New.LocInt v := ⟨(u_ns⁻¹).1, by
    change Valued.v (u_ns⁻¹).1 ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu_v, inv_one]⟩
  let u_int : (New.LocInt v)ˣ := ⟨u₀, u_inv, Subtype.ext u_ns.mul_inv, Subtype.ext u_ns.inv_mul⟩
  let diag1 : GL (Fin 2) (New.LocInt v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![u_int, 1]) (by simp [Matrix.det_diagonal])
  let diag2 : GL (Fin 2) (New.LocInt v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, u_int]) (by simp [Matrix.det_diagonal])
  let l1 : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) diag1
  let l2 : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) diag2
  have hl1I : l1 ∈ I_v := ⟨diag1, by change (Matrix.GeneralLinearGroup.map _ diag1).1 1 0 = 0; simp [diag1], rfl⟩
  have hl2I : l2 ∈ I_v := ⟨diag2, by change (Matrix.GeneralLinearGroup.map _ diag2).1 1 0 = 0; simp [diag2], rfl⟩
  have hl1K : l1 ∈ K_v := localIwahori_le_localIntGL v hl1I
  have hl1_det : localQuadChar F d w hwσ l1.det = -1 := by
    have : l1.det = u_ns := by
      apply Units.ext
      change l1.1.det = u_ns.1
      rw [Matrix.det_fin_two]
      simp [l1, diag1, u_int, u₀]
    rw [this]; exact hu_neg
  have hl1_00 : localQuadCharVal F d w hwσ (l1.1 0 0) = -1 := by
    have : l1.1 0 0 = u_ns.1 := rfl
    rw [this]; simp [localQuadCharVal, u_ns.ne_zero, hu_neg]
  have hl2_det : localQuadChar F d w hwσ l2.det = -1 := by
    have : l2.det = u_ns := by
      apply Units.ext
      change l2.1.det = u_ns.1
      rw [Matrix.det_fin_two]
      simp [l2, diag2, u_int, u₀]
    rw [this]; exact hu_neg
  have hl2_00 : localQuadCharVal F d w hwσ (l2.1 0 0) = 1 := by
    have : l2.1 0 0 = 1 := rfl
    rw [this]
    simp only [localQuadCharVal, one_ne_zero, ↓reduceDIte, localQuadChar]
    split_ifs with h
    · rfl
    · exact (h ⟨1, by simp⟩).elim
  refine ⟨?_, ?_, ?_⟩
  · intro _
    refine sum_coset_eq_zero_of_sign K_v K_ram (fun g ↦ localQuadChar F d w hwσ g.det)
      (fun g _ k hk ↦ ?_) ⟨l1, hl1K⟩ (fun g _ ↦ ?_)
    · rw [map_mul, localQuadChar_mul hd hd8 hσ w hwσ hram,
        (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).2.2, mul_one]
    · rw [map_mul, localQuadChar_mul hd hd8 hσ w hwσ hram, hl1_det, neg_one_mul]
  · intro _
    refine sum_coset_eq_zero_of_sign I_v K_ram (fun g ↦ localQuadCharVal F d w hwσ (g.1 0 0))
      (fun g hg k hk ↦ ?_) ⟨l1, hl1I⟩ (fun g hg ↦ ?_)
    · rw [localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hg (localRamBaseSubgroup_le_localIwahori v hk),
        (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1, mul_one]
    · rw [localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hl1I hg, hl1_00, neg_one_mul]
  · intro _
    refine sum_coset_eq_zero_of_sign I_v K_ram
      (fun g ↦ localQuadChar F d w hwσ g.det * localQuadCharVal F d w hwσ (g.1 0 0))
      (fun g hg k hk ↦ ?_) ⟨l2, hl2I⟩ (fun g hg ↦ ?_)
    · rw [map_mul, localQuadChar_mul hd hd8 hσ w hwσ hram,
        (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).2.2, mul_one,
        localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hg (localRamBaseSubgroup_le_localIwahori v hk),
        (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1, mul_one]
    · rw [map_mul, localQuadChar_mul hd hd8 hσ w hwσ hram, hl2_det,
        localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hl2I hg, hl2_00, one_mul, neg_one_mul,
        neg_mul]

lemma finite_coset_of_isCompact_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Subgroup G) (hU : IsOpen (U : Set G)) {S : Set G}
    (hS : IsCompact S) :
    {q : G ⧸ U | ∃ u ∈ U, q.out * u ∈ S}.Finite := by
  let cover : (G ⧸ U) → Set G := fun q ↦ (fun x ↦ q.out * x) '' (U : Set G)
  have hopen : ∀ q, IsOpen (cover q) := fun q ↦
    (Homeomorph.mulLeft q.out).isOpen_image.mpr hU
  have hcov : S ⊆ ⋃ q : G ⧸ U, cover q := fun x _ ↦ by
    refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk x, ?_⟩
    have hx : (QuotientGroup.mk x : G ⧸ U).out⁻¹ * x ∈ U :=
      QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk x))
    exact ⟨_, hx, by simp⟩
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover cover hopen hcov
  refine T.finite_toSet.subset fun q ⟨u, hu, hmem⟩ ↦ ?_
  obtain ⟨t, htT, htmem⟩ := Set.mem_iUnion₂.mp (hT hmem)
  rcases htmem with ⟨v, hv, heq⟩
  have heq' : q.out * u = t.out * v := heq.symm
  have hqt : q = t := by
    calc q = QuotientGroup.mk (q.out * u) := by
          rw [← Quotient.out_eq' q]; exact (QuotientGroup.eq.mpr (by simpa using hu)).symm
      _ = QuotientGroup.mk (t.out * v) := by rw [heq']
      _ = t := by
          rw [← Quotient.out_eq' t]; exact QuotientGroup.eq.mpr (by simpa using hv)
  exact hqt ▸ htT

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
