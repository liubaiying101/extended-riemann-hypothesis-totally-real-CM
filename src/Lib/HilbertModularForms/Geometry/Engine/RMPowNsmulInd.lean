module

public import Lib.HilbertModularForms.Geometry.Engine.RMFiberMap
import Lib.HilbertModularForms.Geometry.Engine.RMActCoordPull
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_pow_nsmul_eq_zero_base [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k)
    (hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B)
    {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    {T : Over (Spec (.of B))} (y : T ⟶ xshFiber Xsh z')
    (hy_red : ∀ (C : CommRingCat) (χ : Spec C ⟶ Spec (.of k))
      (u : (Over.map (specMap π_B.toRingHom)).obj (Over.mk χ) ⟶ T), u ≫ y = 0)
    (C : CommRingCat) (u : Spec C ⟶ T.left) :
    let b := u ≫ T.hom
    let I_C := Ideal.map (Spec.preimage b).hom (IsLocalRing.maximalIdeal B)
    let q_1 := CommRingCat.ofHom (Ideal.Quotient.mk (I_C ^ 1))
    (Over.homMk (Spec.map q_1 ≫ u) rfl :
      Over.mk (Spec.map q_1 ≫ b) ⟶ T) ≫ y = 0 := by
  intro b I_C q_1
  let r_B := Spec.preimage b
  let h_ker : RingHom.ker π_B.toRingHom ≤ RingHom.ker (q_1.hom.comp r_B.hom) := fun m hm ↦ by
    simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, q_1,
      CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem]
    simpa [pow_one] using Ideal.mem_map_of_mem _ (hker_π ▸ hm)
  let χ₀ : k →+* C ⧸ I_C ^ 1 :=
    ringHomLiftOfSurj π_B.toRingHom (fun x ↦ ⟨algebraMap k B x, by simp⟩)
      (q_1.hom.comp r_B.hom) h_ker
  have h_fac : Spec.map q_1 ≫ b = specMap χ₀ ≫ specMap π_B.toRingHom := by
    have hb_eq : b = Spec.map r_B := (Spec.map_preimage b).symm
    conv_lhs => rhs; rw [hb_eq]
    dsimp only [specMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext s
    exact (ringHomLiftOfSurj_comp_apply π_B.toRingHom (fun x ↦ ⟨algebraMap k B x, by simp⟩)
      (q_1.hom.comp r_B.hom) h_ker s).symm
  let u' : (Over.map (specMap π_B.toRingHom)).obj (Over.mk (specMap χ₀)) ⟶ T :=
    Over.homMk (U := (Over.map (specMap π_B.toRingHom)).obj (Over.mk (specMap χ₀))) (V := T)
      (Spec.map q_1 ≫ u) h_fac
  have h_res := hy_red _ (specMap χ₀) u'
  have h_eq : (Over.homMk (U := Over.mk (Spec.map q_1 ≫ b)) (V := T)
      (Spec.map q_1 ≫ u) rfl) =
      eqToHom (congrArg Over.mk h_fac) ≫ u' := by
    apply Over.OverMorphism.ext
    change Spec.map q_1 ≫ u = (eqToHom (congrArg Over.mk h_fac)).left ≫ (Spec.map q_1 ≫ u)
    have h_l : ∀ {a₁ a₂ : Spec (.of (C ⧸ I_C ^ 1)) ⟶ Spec (.of B)}
        (h : a₁ = a₂), (eqToHom (congrArg Over.mk h)).left = 𝟙 _ := by
      intro _ _ h; subst h; rfl
    rw [h_l h_fac, Category.id_comp]
  rw [h_eq, Category.assoc, h_res, AddMonObj.comp_zero]

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma pow_nsmul_eq_zero_step_aux
    {d : ℕ} {B : Type} [CommRing B] [IsLocalRing B] {A : Over (Spec (.of B))} [New.AddObj A]
    (hA : SmoothOfRelativeDimension d A.hom)
    {p : ℕ} {T : Over (Spec (.of B))} (y : T ⟶ A) (r : ℕ) (hr : 1 ≤ r)
    {C R₀ R₁ : CommRingCat} (q₀ : C ⟶ R₀) (q₁ : C ⟶ R₁) (φ : R₁ ⟶ R₀)
    [New.IsSqZeroExt φ] (hq : Spec.map φ ≫ Spec.map q₁ = Spec.map q₀)
    (hp_zero : ((p : ℕ) : R₁) = 0)
    (u : Spec C ⟶ T.left)
    (ih : p ^ (r - 1) • ((Over.homMk (Spec.map q₀ ≫ u) rfl :
      Over.mk (Spec.map q₀ ≫ u ≫ T.hom) ⟶ T) ≫ y) = 0) :
    p ^ r • ((Over.homMk (Spec.map q₁ ≫ u) rfl :
      Over.mk (Spec.map q₁ ≫ u ≫ T.hom) ⟶ T) ≫ y) = 0 := by
  let b := u ≫ T.hom
  let m_u : Over.mk (Spec.map q₁ ≫ b) ⟶ T := Over.homMk (Spec.map q₁ ≫ u) rfl
  let w : Over.mk (Spec.map q₁ ≫ b) ⟶ A := p ^ (r - 1) • (m_u ≫ y)
  have hw_inf : New.IsInfinitesimal φ w := by
    have hq_b : Spec.map φ ≫ Spec.map q₁ ≫ b = Spec.map q₀ ≫ b := by
      rw [← Category.assoc, hq]
    let m_φ : Over.mk (Spec.map φ ≫ Spec.map q₁ ≫ b) ⟶ Over.mk (Spec.map q₁ ≫ b) :=
      Over.homMk (Spec.map φ) rfl
    have h_hom_eq :
        m_φ ≫ m_u =
        eqToHom (congrArg Over.mk hq_b) ≫
          (Over.homMk (U := Over.mk (Spec.map q₀ ≫ b)) (V := T)
            (Spec.map q₀ ≫ u) rfl) := by
      apply Over.OverMorphism.ext
      change Spec.map φ ≫ Spec.map q₁ ≫ u =
        (eqToHom (congrArg Over.mk hq_b)).left ≫ Spec.map q₀ ≫ u
      have h_l : ∀ {a₁ a₂ : Spec R₀ ⟶ Spec (.of B)} (h : a₁ = a₂),
          (eqToHom (congrArg Over.mk h)).left = 𝟙 _ := by
        intro _ _ h; subst h; rfl
      rw [h_l hq_b, Category.id_comp, ← Category.assoc, hq]
    change m_φ ≫ w = 0
    dsimp only [w]
    rw [over_comp_nsmul _ m_φ (m_u ≫ y), ← Category.assoc m_φ m_u y, h_hom_eq,
      Category.assoc (eqToHom (congrArg Over.mk hq_b)) _ y,
      ← over_comp_nsmul _ (eqToHom (congrArg Over.mk hq_b)) _, ih, AddMonObj.comp_zero]
  have hkill := hw_inf.nsmul_eq_zero hA
    (Over.homMk (U := Over.mk (Spec.map q₁ ≫ b)) (V := Over.mk (𝟙 (Spec (.of B))))
      (Spec.map q₁ ≫ b) (Category.comp_id _).symm) hp_zero
  dsimp only [w] at hkill
  have h_pow_eq : r = (r - 1) + 1 := by omega
  have h_pow_mul : p ^ r = p * p ^ (r - 1) := by conv_lhs => rw [h_pow_eq, pow_succ']
  change p ^ r • (m_u ≫ y) = 0
  rw [h_pow_mul, mul_smul]
  exact hkill

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_pow_nsmul_eq_zero_step [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {p : ℕ} {B : Type} [CommRing B] [IsLocalRing B] (hpB : (p : B) = 0)
    {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    {T : Over (Spec (.of B))} (y : T ⟶ xshFiber Xsh z')
    (r : ℕ) (hr : 1 ≤ r) (C : CommRingCat) (u : Spec C ⟶ T.left)
    (ih_r : let b := u ≫ T.hom
      let I_C := Ideal.map (Spec.preimage b).hom (IsLocalRing.maximalIdeal B)
      let q_r := CommRingCat.ofHom (Ideal.Quotient.mk (I_C ^ r))
      p ^ (r - 1) • ((Over.homMk (Spec.map q_r ≫ u) rfl :
        Over.mk (Spec.map q_r ≫ b) ⟶ T) ≫ y) = 0) :
    let b := u ≫ T.hom
    let I_C := Ideal.map (Spec.preimage b).hom (IsLocalRing.maximalIdeal B)
    let q_r1 := CommRingCat.ofHom (Ideal.Quotient.mk (I_C ^ (r + 1)))
    p ^ r • ((Over.homMk (Spec.map q_r1 ≫ u) rfl :
      Over.mk (Spec.map q_r1 ≫ b) ⟶ T) ≫ y) = 0 := by
  intro b I_C q_r1
  let I_le : I_C ^ (r + 1) ≤ I_C ^ r := Ideal.pow_le_pow_right (Nat.le_succ r)
  let φ_r := CommRingCat.ofHom (Ideal.Quotient.factor I_le)
  have : New.IsSqZeroExt φ_r :=
    ⟨Ideal.Quotient.factor_surjective I_le, fun {x y'} hx hy' ↦ by
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y'
      have hxI : x₀ ∈ I_C ^ r := Ideal.Quotient.eq_zero_iff_mem.mp hx
      have hyI : y₀ ∈ I_C ^ r := Ideal.Quotient.eq_zero_iff_mem.mp hy'
      change Ideal.Quotient.mk (I_C ^ (r + 1)) (x₀ * y₀) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right (by omega : r + 1 ≤ r + r)
        (pow_add I_C r r ▸ Ideal.mul_mem_mul hxI hyI)⟩
  let q_r0 := CommRingCat.ofHom (Ideal.Quotient.mk (I_C ^ r))
  have hq_fac : Spec.map φ_r ≫ Spec.map q_r1 = Spec.map q_r0 := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.factor_comp_mk I_le))
  have hp_zero : ((p : ℕ) : (C ⧸ I_C ^ (r + 1))) = 0 := by
    have hpC : (p : C) = 0 := by rw [← map_natCast (Spec.preimage b).hom p, hpB, map_zero]
    rw [← map_natCast (Ideal.Quotient.mk (I_C ^ (r + 1))), hpC, map_zero]
  exact pow_nsmul_eq_zero_step_aux (xshFiber_smoothOfRelativeDimension Xsh z')
    y r hr q_r0 q_r1 φ_r hq_fac hp_zero u ih_r

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_pow_nsmul_eq_zero_ind [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k)
    (hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B)
    {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    {T : Over (Spec (.of B))} (y : T ⟶ xshFiber Xsh z')
    (hy_red : ∀ (C : CommRingCat) (χ : Spec C ⟶ Spec (.of k))
      (u : (Over.map (specMap π_B.toRingHom)).obj (Over.mk χ) ⟶ T), u ≫ y = 0) :
    ∀ r : ℕ, 1 ≤ r → ∀ (C : CommRingCat) (u : Spec C ⟶ T.left),
      let b := u ≫ T.hom
      let I_C := Ideal.map (Spec.preimage b).hom (IsLocalRing.maximalIdeal B)
      let q_r := CommRingCat.ofHom (Ideal.Quotient.mk (I_C ^ r))
      p ^ (r - 1) • ((Over.homMk (Spec.map q_r ≫ u) rfl :
        Over.mk (Spec.map q_r ≫ b) ⟶ T) ≫ y) = 0 := by
  have hpB : (p : B) = 0 := by
    rw [← map_natCast (algebraMap k B) p, CharP.cast_eq_zero k p, map_zero]
  intro r hr C u
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using xsh_pow_nsmul_eq_zero_base Xsh π_B hker_π y hy_red C u
    · exact xsh_pow_nsmul_eq_zero_step Xsh hpB y r (Nat.one_le_iff_ne_zero.mpr hr0) C u
        (ih (Nat.one_le_iff_ne_zero.mpr hr0))

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_pow_nsmul_eq_zero_of_comp_residue [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) {M : ℕ} (hM : IsLocalRing.maximalIdeal B ^ M = ⊥)
    {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    {T : Over (Spec (.of B))} (y : T ⟶ xshFiber Xsh z')
    (hy_red : ∀ (C : CommRingCat) (χ : Spec C ⟶ Spec (.of k))
      (u : (Over.map (specMap π_B.toRingHom)).obj (Over.mk χ) ⟶ T), u ≫ y = 0) :
    p ^ (M - 1) • y = 0 := by
  have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
      fun x ↦ ⟨algebraMap k B x, by simp⟩)
  rcases eq_or_ne M 0 with rfl | hM0
  · have htriv : (1 : B) = 0 := by rw [← Ideal.mem_bot, ← hM]; simp
    exact absurd htriv one_ne_zero
  · refine Over.OverMorphism.ext (New.hom_ext_of_cover .one fun _ C u _ ↦ ?_)
    let b := u ≫ T.hom
    let I_C := Ideal.map (Spec.preimage b).hom (IsLocalRing.maximalIdeal B)
    have hIC_bot : I_C ^ M = ⊥ := by dsimp [I_C]; rw [← Ideal.map_pow, hM, Ideal.map_bot]
    let q_M := CommRingCat.ofHom (Ideal.Quotient.mk (I_C ^ M))
    have h_iso_q : IsIso q_M := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, Ideal.Quotient.mk_surjective⟩
      change Ideal.Quotient.mk (I_C ^ M) x = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, hIC_bot, Ideal.mem_bot] at hx
      exact hx
    have h_ind_M := xsh_pow_nsmul_eq_zero_ind Xsh π_B hker_π y hy_red M
      (Nat.one_le_iff_ne_zero.mpr hM0) C u
    let q_M_over : Over.mk (Spec.map q_M ≫ b) ⟶ Over.mk b :=
      Over.homMk (U := Over.mk (Spec.map q_M ≫ b)) (V := Over.mk b) (Spec.map q_M) rfl
    have : IsIso q_M_over :=
      ⟨Over.homMk (U := Over.mk b) (V := Over.mk (Spec.map q_M ≫ b))
        (inv (Spec.map q_M)) (by dsimp; rw [IsIso.inv_comp_eq]),
        Over.OverMorphism.ext (by simp [q_M_over]),
        Over.OverMorphism.ext (by simp [q_M_over])⟩
    let u_over : Over.mk b ⟶ T := Over.homMk (U := Over.mk b) (V := T) u rfl
    have h_fac : (Over.homMk (U := Over.mk (Spec.map q_M ≫ b)) (V := T)
          (Spec.map q_M ≫ u) rfl) = q_M_over ≫ u_over := Over.OverMorphism.ext rfl
    change p ^ (M - 1) • ((Over.homMk (U := Over.mk (Spec.map q_M ≫ b)) (V := T)
        (Spec.map q_M ≫ u) rfl) ≫ y) = 0 at h_ind_M
    rw [h_fac, Category.assoc q_M_over u_over y, ← over_comp_nsmul _ q_M_over] at h_ind_M
    have h_zero := (cancel_epi q_M_over).mp (h_ind_M.trans (AddMonObj.comp_zero _).symm)
    rw [← over_comp_nsmul _ u_over y] at h_zero
    exact congrArg Over.Hom.left h_zero


end Lib.HilbertModularForms.Geometry.Engine
