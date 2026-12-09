module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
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

section LocalRamHelpers
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localQuadChar_inv {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (x : (New.LocField (w.below F))ˣ) :
    localQuadChar F d w hwσ x⁻¹ = localQuadChar F d w hwσ x := by
  have h1 : localQuadChar F d w hwσ (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel]
    simp only [localQuadChar]
    split_ifs with h
    · rfl
    · exact (h ⟨1, by simp⟩).elim
  rw [localQuadChar_mul hd hd8 hσ w hwσ hram] at h1
  rcases localQuadChar_sq w hwσ x with hx | hx <;> rcases localQuadChar_sq w hwσ x⁻¹ with hy | hy <;>
    simp_all

lemma localQuadCharVal_mul {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (x y : New.LocField (w.below F)) :
    localQuadCharVal F d w hwσ (x * y) =
      localQuadCharVal F d w hwσ x * localQuadCharVal F d w hwσ y := by
  by_cases hx : x = 0
  · subst hx; simp [localQuadCharVal]
  · by_cases hy : y = 0
    · subst hy; simp [localQuadCharVal]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [localQuadCharVal, hx, hy, hxy, ↓reduceDIte]
      rw [show Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl]
      exact localQuadChar_mul hd hd8 hσ w hwσ hram _ _

end LocalRamHelpers

section RamHeckeDecomp

open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localIwahori_le_localIntGL {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    localIwahori v ≤ New.localIntGL (Fin 2) v := by
  rintro g ⟨g₀, _, rfl⟩
  exact ⟨g₀, rfl⟩

lemma localRamBaseSubgroup_le_localIwahori {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) : localRamBaseSubgroup v ≤ localIwahori v := by
  rintro g ⟨g₀, hg₀, rfl⟩
  exact ⟨g₀, hg₀.1, rfl⟩

lemma mem_localIwahori_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    g ∈ localIwahori v ↔ g ∈ New.localIntGL (Fin 2) v ∧ Valued.v (g.1 1 0) < 1 := by
  constructor
  · rintro ⟨g₀, hg₀, rfl⟩
    refine ⟨⟨g₀, rfl⟩, ?_⟩
    have h0 : IsLocalRing.residue (New.LocInt v) (g₀.1 1 0) = 0 := hg₀
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp h0
  · rintro ⟨⟨g₀, rfl⟩, h10⟩
    refine ⟨g₀, ?_, rfl⟩
    change IsLocalRing.residue (New.LocInt v) (g₀.1 1 0) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr h10

lemma isOpen_localIwahori {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    IsOpen (localIwahori v : Set (GL (Fin 2) (New.LocField v))) := by
  have h_eq : (localIwahori v : Set (GL (Fin 2) (New.LocField v))) =
      (New.localIntGL (Fin 2) v : Set _) ∩ {g | Valued.v (g.1 1 0) < 1} := by
    ext g; exact mem_localIwahori_iff v g
  rw [h_eq]
  refine (New.isOpen_localIntGL v).inter ?_
  exact (New.isOpen_v_lt (w := v) 1).preimage (by fun_prop)

lemma isCompact_localIwahori {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    IsCompact (localIwahori v : Set (GL (Fin 2) (New.LocField v))) := by
  have h_eq : (localIwahori v : Set (GL (Fin 2) (New.LocField v))) =
      (New.localIntGL (Fin 2) v : Set _) ∩ {g | Valued.v (g.1 1 0) < 1} := by
    ext g; exact mem_localIwahori_iff v g
  rw [h_eq]
  refine (New.isCompact_localIntGL v).inter_right ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  have hg1 : 1 ≤ Valued.v (g.1 1 0) := not_lt.mp hg
  refine ⟨{h : GL (Fin 2) (New.LocField v) | Valued.v (h.1 1 0 - g.1 1 0) < 1}, ?_, ?_, ?_⟩
  · intro h hh hlt
    have hneq : Valued.v (g.1 1 0) ≠ Valued.v (h.1 1 0 - g.1 1 0) :=
      (lt_of_lt_of_le hh hg1).ne'
    have hval : Valued.v (h.1 1 0) = Valued.v (g.1 1 0) := by
      rw [show h.1 1 0 = g.1 1 0 + (h.1 1 0 - g.1 1 0) by ring,
        Valued.v.map_add_of_distinct_val hneq]
      exact max_eq_left (hh.le.trans hg1)
    exact not_lt_of_ge (hval ▸ hg1) hlt
  · exact (New.isOpen_v_lt (w := v) 1).preimage (by fun_prop)
  · simp [zero_lt_one]

def quotientComapEquiv {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (H : Subgroup B) : A ⧸ H.comap f ≃ B ⧸ H where
  toFun := Quotient.lift (fun a ↦ (f a : B ⧸ H)) fun a₁ a₂ h ↦ QuotientGroup.eq.mpr (by
    rw [← map_inv, ← map_mul]
    exact QuotientGroup.leftRel_apply.mp h)
  invFun := Quotient.lift (fun b ↦ ((hf b).choose : A ⧸ H.comap f)) fun b₁ b₂ h ↦
    QuotientGroup.eq.mpr (by
      change f (((hf b₁).choose)⁻¹ * (hf b₂).choose) ∈ H
      rw [map_mul, map_inv, (hf b₁).choose_spec, (hf b₂).choose_spec]
      exact QuotientGroup.leftRel_apply.mp h)
  left_inv := Quotient.ind fun a ↦ QuotientGroup.eq.mpr (by
    change f (((hf (f a)).choose)⁻¹ * a) ∈ H
    rw [map_mul, map_inv, (hf (f a)).choose_spec, inv_mul_cancel]
    exact H.one_mem)
  right_inv := Quotient.ind fun b ↦ QuotientGroup.eq.mpr (by
    rw [(hf b).choose_spec, inv_mul_cancel]
    exact H.one_mem)

def quotientTowerEquiv {G : Type*} [Group G] (K U : Subgroup G) (hKU : K ≤ U) :
    (G ⧸ U) × (U ⧸ K.subgroupOf U) ≃ (G ⧸ K) where
  toFun p := p.2.liftOn (fun u ↦ ((p.1.out * u.1 : G) : G ⧸ K)) fun u₁ u₂ h ↦
    QuotientGroup.eq.mpr (by
      have h12 : (u₁.1)⁻¹ * u₂.1 ∈ K := (QuotientGroup.leftRel_apply (s := K.subgroupOf U)).mp h
      change (p.1.out * u₁.1)⁻¹ * (p.1.out * u₂.1) ∈ K
      simpa [mul_assoc] using h12)
  invFun := Quotient.lift (fun x : G ↦
    ((x : G ⧸ U), QuotientGroup.mk ⟨((x : G ⧸ U)).out⁻¹ * x,
      QuotientGroup.eq.mp (Quotient.out_eq' (x : G ⧸ U))⟩))
    fun x y h ↦ by
      have hxy : x⁻¹ * y ∈ K := QuotientGroup.leftRel_apply.mp h
      have hq : (x : G ⧸ U) = (y : G ⧸ U) := QuotientGroup.eq.mpr (hKU hxy)
      refine Prod.ext hq (QuotientGroup.eq.mpr ?_)
      change ((((x : G ⧸ U)).out⁻¹ * x)⁻¹ * (((y : G ⧸ U)).out⁻¹ * y)) ∈ K
      rw [congrArg Quotient.out hq]
      simpa [mul_assoc] using hxy
  left_inv p := by
    rcases p with ⟨q, u⟩
    induction u using Quotient.ind with | _ u =>
      dsimp only
      have hq : ((q.out * u.1 : G) : G ⧸ U) = q := by
        calc ((q.out * u.1 : G) : G ⧸ U) = ((q.out : G) : G ⧸ U) :=
              QuotientGroup.eq.mpr (by simp [u.2])
          _ = q := Quotient.out_eq' q
      refine Prod.ext hq (QuotientGroup.eq.mpr ?_)
      change ((((q.out * u.1 : G) : G ⧸ U).out⁻¹ * (q.out * u.1))⁻¹ * u.1) ∈ K
      rw [congrArg Quotient.out hq]
      simp [K.one_mem]
  right_inv r := by
    induction r using Quotient.ind with | _ x =>
      dsimp only
      exact QuotientGroup.eq.mpr (by
        change (((x : G ⧸ U).out * ((x : G ⧸ U).out⁻¹ * x))⁻¹ * x) ∈ K
        simp [K.one_mem])

lemma gl_map_LocInt_inj {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {a b : GL (Fin 2) (New.LocInt v)}
    (h : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) a =
         Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) b) :
    a = b :=
  Units.ext (Matrix.ext fun i j ↦ Subtype.ext (congrArg (fun M : GL (Fin 2) (New.LocField v) ↦ M.1 i j) h))

lemma residue_GL_surjective {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    Function.Surjective
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (IsLocalRing.residue (New.LocInt v))) := by
  intro M
  choose A hA using fun i j ↦ IsLocalRing.residue_surjective (M.1 i j)
  let Am : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.of A
  have hdet_res : IsLocalRing.residue (New.LocInt v) Am.det = M.det.val := by
    simp [Am, Matrix.det_fin_two, map_sub, map_mul, hA]
  have hdet_v : Valued.v (Am.det : New.LocField v) = 1 := by
    refine le_antisymm Am.det.2 (not_lt.mp fun hlt ↦ M.det.ne_zero ?_)
    rw [← hdet_res, IsLocalRing.residue_eq_zero_iff]
    exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt
  have hunit : IsUnit Am.det := isUnit_iff_exists_inv.mpr ⟨⟨(Am.det : New.LocField v)⁻¹, by
    change Valued.v (Am.det : New.LocField v)⁻¹ ≤ 1
    rw [map_inv₀, hdet_v, inv_one]⟩, Subtype.ext (mul_inv_cancel₀
      (Valued.v.zero_iff.not.mp (by rw [hdet_v]; exact one_ne_zero)))⟩
  refine ⟨Matrix.GeneralLinearGroup.mk'' Am hunit, Units.ext ?_⟩
  ext i j
  change IsLocalRing.residue (New.LocInt v) (Am i j) = M.1 i j
  simp [Am, hA]

lemma card_localIntGL_quot_localIwahori {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) :
    Nat.card (New.localIntGL (Fin 2) v ⧸
      (localIwahori v).subgroupOf (New.localIntGL (Fin 2) v)) = v.q + 1 := by
  let k := New.ResField v
  let incl : GL (Fin 2) (New.LocInt v) →* New.localIntGL (Fin 2) v :=
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))).codRestrict
      (New.localIntGL (Fin 2) v) fun g₀ ↦ ⟨g₀, rfl⟩
  have hincl_bij : Function.Bijective incl := by
    constructor
    · intro a b hab
      exact gl_map_LocInt_inj v (congrArg Subtype.val hab)
    · rintro ⟨g, ⟨g₀, rfl⟩⟩
      exact ⟨g₀, Subtype.ext rfl⟩
  let eInt : GL (Fin 2) (New.LocInt v) ≃* New.localIntGL (Fin 2) v :=
    MulEquiv.ofBijective incl hincl_bij
  let red : GL (Fin 2) (New.LocInt v) →* GL (Fin 2) k :=
    Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v))
  have hsub : ((localIwahori v).subgroupOf (New.localIntGL (Fin 2) v)).comap eInt.toMonoidHom =
      (resBorel k).comap red := by
    ext g₀
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨g₁, hg₁, hEq⟩
      obtain rfl := gl_map_LocInt_inj v hEq
      exact hg₁
    · intro hg₀
      exact ⟨g₀, hg₀, rfl⟩
  have h0 : GL (Fin 2) (New.LocInt v) ⧸
      ((localIwahori v).subgroupOf (New.localIntGL (Fin 2) v)).comap eInt.toMonoidHom ≃
      New.localIntGL (Fin 2) v ⧸ (localIwahori v).subgroupOf (New.localIntGL (Fin 2) v) :=
    quotientComapEquiv eInt.toMonoidHom eInt.surjective _
  have h1 : GL (Fin 2) (New.LocInt v) ⧸ (resBorel k).comap red ≃ GL (Fin 2) k ⧸ resBorel k :=
    quotientComapEquiv red (residue_GL_surjective v) (resBorel k)
  let f : GL (Fin 2) k → Option k := fun M ↦ if M.1 1 0 = 0 then none else some (M.1 0 0 / M.1 1 0)
  have hf_inv (M₁ M₂ : GL (Fin 2) k) : f M₁ = f M₂ ↔ M₁⁻¹ * M₂ ∈ resBorel k := by
    change (if M₁.1 1 0 = 0 then none else some (M₁.1 0 0 / M₁.1 1 0)) =
        (if M₂.1 1 0 = 0 then none else some (M₂.1 0 0 / M₂.1 1 0)) ↔ (M₁⁻¹ * M₂).1 1 0 = 0
    have hmul : (M₁⁻¹ * M₂).1 1 0 =
        (M₁.det.val)⁻¹ * (-(M₁.1 1 0) * M₂.1 0 0 + M₁.1 0 0 * M₂.1 1 0) := by
      have hM₁ : (M₁⁻¹).1 = M₁.1⁻¹ := (Matrix.inv_eq_left_inv M₁.inv_mul).symm
      rw [Units.val_mul, hM₁, Matrix.inv_def, Matrix.adjugate_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, smul_eq_mul]
      ring
    rw [hmul, mul_eq_zero, inv_eq_zero, or_iff_right M₁.det.ne_zero]
    by_cases h10 : M₁.1 1 0 = 0 <;> by_cases h20 : M₂.1 1 0 = 0
    · simp [h10, h20]
    · have h1_00 : M₁.1 0 0 ≠ 0 := fun h0 ↦ by
        have hd : M₁.1.det = 0 := by simp [Matrix.det_fin_two, h0, h10]
        exact M₁.det.ne_zero hd
      simp [h10, h20, h1_00]
    · have h2_00 : M₂.1 0 0 ≠ 0 := fun h0 ↦ by
        have hd : M₂.1.det = 0 := by simp [Matrix.det_fin_two, h0, h20]
        exact M₂.det.ne_zero hd
      simp [h10, h20, h2_00]
    · simp only [h10, h20, ↓reduceIte, Option.some.injEq]
      rw [div_eq_div_iff h10 h20]
      constructor <;> intro h <;> linear_combination h
  let s (x : k) : GL (Fin 2) k :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![x, 1], ![1, 0]])
      (by rw [Matrix.det_fin_two]; simp [isUnit_iff_ne_zero])
  have hs10 (x : k) : (s x).1 1 0 = 1 := rfl
  have hs00 (x : k) : (s x).1 0 0 = x := rfl
  let e : GL (Fin 2) k ⧸ resBorel k ≃ Option k :=
    { toFun := Quotient.lift f fun a b h ↦ (hf_inv a b).mpr (QuotientGroup.leftRel_apply.mp h)
      invFun := fun o ↦ o.elim (QuotientGroup.mk (1 : GL (Fin 2) k)) (fun x ↦ QuotientGroup.mk (s x))
      left_inv := Quotient.ind fun M ↦ by
        change (f M).elim (QuotientGroup.mk (1 : GL (Fin 2) k))
          (fun x ↦ QuotientGroup.mk (s x)) = QuotientGroup.mk M
        dsimp only [f]
        split_ifs with h10
        · exact QuotientGroup.eq.mpr ((hf_inv 1 M).mp (by simp [f, h10]))
        · exact QuotientGroup.eq.mpr ((hf_inv (s (M.1 0 0 / M.1 1 0)) M).mp
            (by simp [f, hs10, hs00, h10]))
      right_inv := fun o ↦ by
        cases o with
        | none => change f 1 = none; simp [f]
        | some x => change f (s x) = some x; simp [f, hs10, hs00] }
  have heq : Nat.card (New.localIntGL (Fin 2) v ⧸
      (localIwahori v).subgroupOf (New.localIntGL (Fin 2) v)) = Nat.card (Option k) := by
    rw [← Nat.card_congr h0, hsub, Nat.card_congr (h1.trans e)]
  let _ : Fintype k := Fintype.ofFinite k
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
    New.card_ResField]

lemma card_localIwahori_quot_ramBase {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    Nat.card (localIwahori (w.below F) ⧸
      (localRamBaseSubgroup (w.below F)).subgroupOf (localIwahori (w.below F))) = 4 := by
  let v := w.below F
  let k := New.ResField v
  let sqHom := (powMonoidHom 2 : kˣ →* kˣ)
  let red : GL (Fin 2) (New.LocInt v) →* GL (Fin 2) k :=
    Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v))
  let inclI : (resBorel k).comap red →* localIwahori v :=
    { toFun := fun g₀ ↦ ⟨Matrix.GeneralLinearGroup.map
          (algebraMap (New.LocInt v) (New.LocField v)) g₀.1, g₀.1, g₀.2, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hinclI_bij : Function.Bijective inclI := by
    constructor
    · intro a b hab
      exact Subtype.ext (gl_map_LocInt_inj v (congrArg Subtype.val hab))
    · rintro ⟨g, ⟨g₀, hg₀, rfl⟩⟩
      exact ⟨⟨g₀, hg₀⟩, Subtype.ext rfl⟩
  let eI : (resBorel k).comap red ≃* localIwahori v := MulEquiv.ofBijective inclI hinclI_bij
  let redI : (resBorel k).comap red →* resBorel k :=
    { toFun := fun g₀ ↦ ⟨red g₀.1, g₀.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hredI_surj : Function.Surjective redI := fun ⟨M, hM⟩ ↦ by
    obtain ⟨g₀, hg₀⟩ := residue_GL_surjective v M
    exact ⟨⟨g₀, by change red g₀ ∈ resBorel k; rw [hg₀]; exact hM⟩, Subtype.ext hg₀⟩
  have hsub : ((localRamBaseSubgroup v).subgroupOf (localIwahori v)).comap eI.toMonoidHom =
      ((resRamSubgroup k).subgroupOf (resBorel k)).comap redI := by
    ext ⟨g₀, hg₀⟩
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨g₁, hg₁, hEq⟩
      obtain rfl := gl_map_LocInt_inj v (hEq.trans rfl)
      exact hg₁
    · intro hR
      exact ⟨g₀, hR, rfl⟩
  have h0 := quotientComapEquiv eI.toMonoidHom eI.surjective
    ((localRamBaseSubgroup v).subgroupOf (localIwahori v))
  have h1 := quotientComapEquiv redI hredI_surj ((resRamSubgroup k).subgroupOf (resBorel k))
  let ψ : resBorel k →* (kˣ ⧸ sqHom.range) × (kˣ ⧸ sqHom.range) :=
    { toFun := fun B ↦
        let hB10 : B.1.1 1 0 = 0 := B.2
        (QuotientGroup.mk
            (Units.mk0 (B.1.1 0 0) fun h0 ↦ B.1.det.ne_zero (by simp [Matrix.det_fin_two, h0, hB10])),
         QuotientGroup.mk
            (Units.mk0 (B.1.1 1 1) fun h0 ↦ B.1.det.ne_zero (by simp [Matrix.det_fin_two, h0, hB10])))
      map_one' := by
        refine Prod.ext (QuotientGroup.eq.mpr ?_) (QuotientGroup.eq.mpr ?_) <;>
        exact ⟨1, Units.ext (by simp)⟩
      map_mul' := fun A B ↦ by
        have hB10 : B.1.1 1 0 = 0 := B.2
        have hA10 : A.1.1 1 0 = 0 := A.2
        refine Prod.ext ?_ ?_ <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10, QuotientGroup.mk_mul] }
  have hψ_surj : Function.Surjective ψ := fun ⟨q₀, q₁⟩ ↦ by
    obtain ⟨u₀, rfl⟩ := Quotient.exists_rep q₀
    obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
    let B : resBorel k :=
      ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![u₀.1, u₁.1])
          (by simp [Matrix.det_diagonal]), by change (Matrix.diagonal ![u₀.1, u₁.1]) 1 0 = 0; simp⟩
    refine ⟨B, Prod.ext ?_ ?_⟩ <;> exact congrArg QuotientGroup.mk (Units.ext rfl)
  have hψ_ker : ψ.ker = (resRamSubgroup k).subgroupOf (resBorel k) := by
    ext B
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Prod.ext_iff, Prod.fst_one, Prod.snd_one]
    have hB10 : B.1.1 1 0 = 0 := B.2
    change QuotientGroup.mk (Units.mk0 (B.1.1 0 0)
        fun h0 ↦ B.1.det.ne_zero (by simp [Matrix.det_fin_two, h0, hB10])) = 1 ∧
      QuotientGroup.mk (Units.mk0 (B.1.1 1 1)
        fun h0 ↦ B.1.det.ne_zero (by simp [Matrix.det_fin_two, h0, hB10])) = 1 ↔
      B.1 ∈ resRamSubgroup k
    rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
      refine ⟨B.2, ⟨u₀, ?_⟩, ⟨u₁, ?_⟩⟩
      · have := congrArg Units.val hu₀; simpa [sqHom, powMonoidHom_apply, sq] using this.symm
      · have := congrArg Units.val hu₁; simpa [sqHom, powMonoidHom_apply, sq] using this.symm
    · rintro ⟨_, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
      refine ⟨⟨u₀, Units.ext ?_⟩, ⟨u₁, Units.ext ?_⟩⟩
      · simpa [sqHom, powMonoidHom_apply, sq] using hu₀.symm
      · simpa [sqHom, powMonoidHom_apply, sq] using hu₁.symm
  have h2 : resBorel k ⧸ (resRamSubgroup k).subgroupOf (resBorel k) ≃
      (kˣ ⧸ sqHom.range) × (kˣ ⧸ sqHom.range) := by
    rw [← hψ_ker]
    exact (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
  have hcard : Nat.card (localIwahori v ⧸
      (localRamBaseSubgroup v).subgroupOf (localIwahori v)) =
      Nat.card ((kˣ ⧸ sqHom.range) × (kˣ ⧸ sqHom.range)) := by
    rw [← Nat.card_congr h0, hsub, Nat.card_congr (h1.trans h2)]
  rw [hcard, Nat.card_prod,
    show Nat.card (kˣ ⧸ sqHom.range) = 2 from resField_sq_index_two hd8 w hram]

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
