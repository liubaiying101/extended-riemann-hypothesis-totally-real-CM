module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP28
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP25
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP27
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma ell_companion_tree_match (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (b_D πD : maxLocalOrder D v₀ hram)
    (hb_trd : quatTrd b_D.1 = 1) (hπD : Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ))
    (hπ_rel : πD.1 * b_D.1 = (1 - b_D.1) * πD.1)
    {c₀_int : New.LocInt v₀} (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀_int = c₀)
    (hb_poly : b_D.1 ^ 2 - b_D.1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (c₀_int : New.LocField v₀) = 0)
    (y : maxLocalOrder D v₀ hram) (d : ℕ)
    (hy_nrd : Valued.v (quatNrd y.1) = WithZero.exp (-(d : ℤ)))
    (hy_trd : Valued.v (quatTrd y.1) ^ 2 ≤ WithZero.exp (-(d : ℤ)))
    (hy_min : ∀ x : New.LocInt v₀,
      WithZero.exp (-(d : ℤ)) ≤ Valued.v (quatNrd (y.1 - algebraMap (New.LocField v₀) (D.atFinPlace v₀) (x : New.LocField v₀))))
    (hy_irr : d = 0 → ∀ r : New.ResField v₀,
      r ^ 2 - (IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd y.1,
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2)⟩) * r +
        (IsLocalRing.residue (New.LocInt v₀) ⟨quatNrd y.1, New.mem_LocInt.mpr y.2⟩) ≠ 0) :
    let K := New.LocField v₀
    let ϖ : K := New.uniformizer v₀
    let t := quatTrd y.1
    let n := quatNrd y.1
    let Γmat : Matrix (Fin 2) (Fin 2) K := 1 + ϖ ^ (m : ℤ) • !![0, -n; 1, t]
    let hΓdet : IsUnit Γmat.det := by
      rw [Matrix.det_fin_two]
      have hdet_eq : Γmat 0 0 * Γmat 1 1 - Γmat 0 1 * Γmat 1 0 = 1 + (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) := by
        simp only [Γmat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.reduceEq, ↓reduceIte]
        ring
      rw [hdet_eq]
      have hlt : Valued.v (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) < 1 := by
        have ht1 : Valued.v t ≤ 1 := v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2
        have hn1 : Valued.v n ≤ 1 := y.2
        have hm1 : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, v_varpi_zpow]; exact (mul_le_of_le_one_right zero_le ht1).trans_lt hm1
        · rw [map_mul, map_pow, v_varpi_zpow]
          exact (mul_le_of_le_one_right zero_le hn1).trans_lt (pow_lt_one₀ zero_le hm1 two_ne_zero)
      have hv1 : Valued.v (1 + (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n)) = 1 :=
        Valued.v.map_one_add_of_lt hlt
      exact isUnit_iff_ne_zero.mpr (Valued.v.zero_iff.not.mp (hv1 ▸ one_ne_zero))
    let Γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Γmat hΓdet
    let δval : D.atFinPlace v₀ := 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y.1
    have hδ_ne : δval ≠ 0 := by
      have hδ_nrd : quatNrd δval = 1 + (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) := by
        have hchar := quatNrd_add (1 : D.atFinPlace v₀)
          (algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y.1)
        change quatNrd (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y.1) = _ at hchar
        rw [map_one, map_mul, quatNrd_algebraMap, one_mul, quat_star_algebraMap_mul,
          quatNrd_sub_algebraMap_mul, quatTrd_star] at hchar
        rw [show δval = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y.1 from rfl, hchar]
        ring
      have hv_nrd : Valued.v (quatNrd δval) = 1 := by
        rw [hδ_nrd]
        have hlt : Valued.v (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) < 1 := by
          have ht1 : Valued.v t ≤ 1 := v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2
          have hn1 : Valued.v n ≤ 1 := y.2
          have hm1 : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
          refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul, v_varpi_zpow]; exact (mul_le_of_le_one_right zero_le ht1).trans_lt hm1
          · rw [map_mul, map_pow, v_varpi_zpow]
            exact (mul_le_of_le_one_right zero_le hn1).trans_lt (pow_lt_one₀ zero_le hm1 two_ne_zero)
        exact Valued.v.map_one_add_of_lt hlt
      exact fun h0 ↦ one_ne_zero (hv_nrd.symm.trans (by simp [h0]))
    let δ : (D.atFinPlace v₀)ˣ :=
      ⟨δval, quatInv δval, quat_mul_inv D v₀ hram hδ_ne, quat_inv_mul D v₀ hram hδ_ne⟩
    localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) Γ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ ∧
    Summable fun q : GL (Fin 2) K ⧸ K_tree v₀ ↦ fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * Γ * q.out) := by
  intro K ϖ t n Γmat hΓdet Γ δval hδ_ne δ
  let R := New.LocInt v₀
  have ht1 : Valued.v t ≤ 1 := v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2
  have hn1 : Valued.v n ≤ 1 := y.2
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -n; 1, t]
  have hΓ_eq : Γ.1 = 1 + ϖ ^ (m : ℤ) • C := rfl
  let S₁ : New.ResField v₀ := IsLocalRing.residue R ⟨quatTrd (b_D.1 * y.1),
    New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y.2))⟩
  let S₂ : New.ResField v₀ := IsLocalRing.residue R ⟨quatTrd ((1 - b_D.1) * y.1),
    New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
      ((maxLocalOrder D v₀ hram).mul_mem ((maxLocalOrder D v₀ hram).sub_mem
        (maxLocalOrder D v₀ hram).one_mem b_D.2) y.2))⟩
  have hdiv_eval := ell_companion_div_eval D 𝒪 hmax v₀ hram m hm ω u hu b_D πD hb_trd hπD hπ_rel y δ rfl
  have _ : ∀ r : ℕ, Finite (R ⧸ locIntPowAdd v₀ r) := fun r ↦ locInt_quot_pow_finite v₀ r
  let _ : ∀ r : ℕ, Fintype (R ⧸ locIntPowAdd v₀ r) := fun r ↦ Fintype.ofFinite (R ⧸ locIntPowAdd v₀ r)
  have hmin : ∀ a : R, WithZero.exp (-(d : ℤ)) ≤ Valued.v ((a : K) ^ 2 - t * (a : K) + n) :=
    fun a ↦ by simpa only [quatNrd_sub_algebraMap] using hy_min a
  obtain ⟨htree_sum, hsum_term⟩ := ell_companion_tree_supp v₀ m hm ω u hu c₀ ht1 hn1 hΓ_eq d hmin
  refine ⟨?_, hsum_term⟩
  rw [htree_sum, hdiv_eval]
  by_cases hd0 : d = 0
  · subst hd0
    rw [Finset.range_one, Finset.sum_singleton]
    have htop : locIntPowAdd v₀ 0 = ⊤ :=
      eq_top_iff.mpr fun r _ ↦ by simpa [locIntPowAdd] using New.mem_LocInt.mp r.property
    have : Subsingleton (R ⧸ locIntPowAdd v₀ 0) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientAddGroup.eq.mpr (htop ▸ trivial)⟩
    rw [Fintype.sum_eq_single (0 : R ⧸ locIntPowAdd v₀ 0) (fun q hq ↦ absurd (Subsingleton.elim q 0) hq)]
    have hx_int : treeVert v₀ (0 : ℤ) ((Quotient.out (0 : R ⧸ locIntPowAdd v₀ 0) : R) : K) ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (by simp [treeVert])
        (by simpa [treeVert] using New.mem_LocInt.mp (Quotient.out (0 : R ⧸ locIntPowAdd v₀ 0) : R).property)
        (by simp [treeVert]) (by simp [treeVert]) (by simp [treeVert, Matrix.det_fin_two])
    rw [Nat.cast_zero, fGL2_conj v₀ m hm ω u hu c₀ hx_int Γ]
    have h1_inv : (1 : GL (Fin 2) K)⁻¹ * Γ * 1 = Γ := by group
    have hle1 : ∀ i j : Fin 2, Valued.v (((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) i j) ≤ 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [C, ht1, hn1]
    rw [← h1_inv, ell_companion_conj_eval v₀ m hm ω u hu c₀ hc₀ ht1 hn1 hΓ_eq 1 hle1]
    have hmat1 : (Matrix.of fun i j ↦ IsLocalRing.residue R ⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) i j,
        New.mem_LocInt.mpr (hle1 i j)⟩) = !![0, -(IsLocalRing.residue R ⟨n, New.mem_LocInt.mpr hn1⟩);
          1, IsLocalRing.residue R ⟨t, New.mem_LocInt.mpr ht1⟩] := by
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · rw [Matrix.of_apply, show (⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) 0 0,
            New.mem_LocInt.mpr (hle1 0 0)⟩ : R) = 0 from Subtype.ext (by simp [C]), map_zero]; rfl
      · rw [Matrix.of_apply, show (⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) 0 1,
            New.mem_LocInt.mpr (hle1 0 1)⟩ : R) = -⟨n, New.mem_LocInt.mpr hn1⟩ from
            Subtype.ext (by simp [C]), map_neg]; rfl
      · rw [Matrix.of_apply, show (⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) 1 0,
            New.mem_LocInt.mpr (hle1 1 0)⟩ : R) = 1 from Subtype.ext (by simp [C]), map_one]; rfl
      · rw [Matrix.of_apply, show (⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) 1 1,
            New.mem_LocInt.mpr (hle1 1 1)⟩ : R) = ⟨t, New.mem_LocInt.mpr ht1⟩ from
            Subtype.ext (by simp [C])]; rfl
    rw [hmat1]
    exact ell_companion_d0_eval D v₀ hram u hu_ne c₀ hc₀ b_D hb_trd hc₀_res hb_poly y (hy_irr rfl)
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hS1_0 : S₁ = 0 := by
      rw [residue_eq_zero_iff_v_lt_one]
      refine v_quatTrd_lt_of_v_quatNrd_lt D v₀ hram ?_
      rw [map_mul, map_mul, hy_nrd]
      exact (mul_le_of_le_one_left zero_le b_D.2).trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
    have hS2_0 : S₂ = 0 := by
      rw [residue_eq_zero_iff_v_lt_one]
      refine v_quatTrd_lt_of_v_quatNrd_lt D v₀ hram ?_
      change Valued.v (quatNrd ((1 - b_D.1) * y.1)) < 1
      rw [map_mul, map_mul, hy_nrd]
      have h1b := (maxLocalOrder D v₀ hram).sub_mem (maxLocalOrder D v₀ hram).one_mem b_D.2
      exact (mul_le_of_le_one_left zero_le h1b).trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
    dsimp only [S₁] at hS1_0
    dsimp only [S₂] at hS2_0
    rw [hS1_0, hS2_0, map_zero, toMul_zero, Units.val_one, inv_one]
    have hqm1 : (v₀.q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v₀.one_lt_q.ne')
    have hdiv_simp : -((v₀.q : ℂ) - 1)⁻¹ * (1 + 1) = -((2 : ℂ) / ((v₀.q : ℂ) - 1)) := by
      field_simp [hqm1]; ring
    rw [hdiv_simp]
    exact ell_companion_d_pos_eval v₀ m hm ω u hu hu_ne c₀ hc₀ ht1 hn1 hΓ_eq d hd_pos hy_nrd hy_trd hmin

omit [IsTotallyReal F] in
lemma ell_match_depthM_optimal_y (D : QuatAlg F)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (y₀ : maxLocalOrder D v₀ hram)
    (hy₀_notin : ∀ x : New.LocField v₀, y₀.1 ≠ algebraMap (New.LocField v₀) (D.atFinPlace v₀) x) :
    ∃ (d : ℕ) (x₀ : New.LocInt v₀),
      Valued.v (quatNrd (y₀.1 - algebraMap (New.LocField v₀) (D.atFinPlace v₀) (x₀ : New.LocField v₀))) =
        WithZero.exp (-(d : ℤ)) ∧
      Valued.v (quatTrd (y₀.1 - algebraMap (New.LocField v₀) (D.atFinPlace v₀) (x₀ : New.LocField v₀))) ^ 2 ≤
        WithZero.exp (-(d : ℤ)) ∧
      ∀ x : New.LocInt v₀,
        WithZero.exp (-(d : ℤ)) ≤
          Valued.v (quatNrd (y₀.1 - algebraMap (New.LocField v₀) (D.atFinPlace v₀) (x : New.LocField v₀))) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hdepth_bdd : ∃ B : ℕ, ∀ x : R,
      WithZero.exp (-(B : ℤ)) < Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K))) := by
    have hi_ex : ∃ i : Fin 4, i ≠ 0 ∧ quatCoord y₀.1 i ≠ 0 := by
      by_contra! hall
      have h1 : y₀.1.imI = 0 := hall 1 (by decide)
      have h2 : y₀.1.imJ = 0 := hall 2 (by decide)
      have h3 : y₀.1.imK = 0 := hall 3 (by decide)
      exact hy₀_notin y₀.1.re (QuaternionAlgebra.ext rfl h1 h2 h3)
    obtain ⟨i, hi0, hi_ne⟩ := hi_ex
    obtain ⟨M, hM⟩ := maxLocalOrder_bdd D v₀ hram
    have hv_ne : Valued.v (quatCoord y₀.1 i) ≠ 0 := Valued.v.zero_iff.not.mpr hi_ne
    obtain ⟨gi, hgi⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
    let k0 : ℕ := ((M : ℤ) - Multiplicative.toAdd gi).toNat + 1
    refine ⟨2 * k0, fun x ↦ ?_⟩
    by_contra! hle
    have hcoord_eq : quatCoord (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K)) i = quatCoord y₀.1 i := by
      fin_cases i
      · exact absurd rfl hi0
      · change y₀.1.imI - 0 = y₀.1.imI; ring
      · change y₀.1.imJ - 0 = y₀.1.imJ; ring
      · change y₀.1.imK - 0 = y₀.1.imK; ring
    have hb := v_quatCoord_of_nrd_le D v₀ hram hM hle i
    rw [hcoord_eq, ← hgi, WithZero.exp, WithZero.coe_le_coe] at hb
    have h1 : Multiplicative.toAdd gi ≤ (M : ℤ) - k0 := by
      simpa [toAdd_ofAdd] using Multiplicative.toAdd_le.mpr hb
    dsimp [k0] at h1; omega
  obtain ⟨B, hB⟩ := hdepth_bdd
  let S_d : Finset ℕ := (Finset.range B).filter fun d ↦
    ∃ x : R, Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K))) = WithZero.exp (-(d : ℤ))
  have hS_ne : S_d.Nonempty := by
    have hne0 : Valued.v (quatNrd y₀.1) ≠ 0 :=
      Valued.v.zero_iff.not.mpr (quatNrd_ne_zero_of_ne_zero D v₀ hram fun h0 ↦
        hy₀_notin 0 (by rw [h0, map_zero]))
    obtain ⟨g0, hg0⟩ := WithZero.ne_zero_iff_exists.mp hne0
    have hg0_le : Multiplicative.toAdd g0 ≤ 0 := by
      have := y₀.2
      change Valued.v (quatNrd y₀.1) ≤ 1 at this
      rw [← hg0, ← WithZero.coe_one, WithZero.coe_le_coe] at this
      exact Multiplicative.toAdd_le.mpr this
    let d0 : ℕ := (-Multiplicative.toAdd g0).toNat
    have hd0_eq : Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) ((0 : R) : K))) =
        WithZero.exp (-(d0 : ℤ)) := by
      simp only [Subring.coe_zero, map_zero, sub_zero, ← hg0]
      congr 1
      exact Multiplicative.toAdd.injective (by dsimp [d0]; omega)
    have hd0_lt : d0 < B := by
      have hlt := hB 0
      rw [hd0_eq, WithZero.exp_lt_exp] at hlt; omega
    exact ⟨d0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd0_lt, 0, hd0_eq⟩⟩
  let d := S_d.max' hS_ne
  have hd_mem := Finset.max'_mem S_d hS_ne
  obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hd_mem).2
  have hd_min : ∀ x : R,
      WithZero.exp (-(d : ℤ)) ≤ Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K))) := by
    intro x
    have hne0 : Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K))) ≠ 0 :=
      Valued.v.zero_iff.not.mpr (quatNrd_ne_zero_of_ne_zero D v₀ hram fun h0 ↦
        hy₀_notin (x : K) (sub_eq_zero.mp h0))
    obtain ⟨gx, hgx⟩ := WithZero.ne_zero_iff_exists.mp hne0
    have hmemx : y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K) ∈ maxLocalOrder D v₀ hram :=
      (maxLocalOrder D v₀ hram).sub_mem y₀.2 (locIntToMaxOrder D v₀ hram x).2
    have hgx_le : Multiplicative.toAdd gx ≤ 0 := by
      change Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K))) ≤ 1 at hmemx
      rw [← hgx, ← WithZero.coe_one, WithZero.coe_le_coe] at hmemx
      exact Multiplicative.toAdd_le.mpr hmemx
    let dx : ℕ := (-Multiplicative.toAdd gx).toNat
    have hdx_eq : Valued.v (quatNrd (y₀.1 - algebraMap K (D.atFinPlace v₀) (x : K))) =
        WithZero.exp (-(dx : ℤ)) := by
      rw [← hgx]; congr 1
      exact Multiplicative.toAdd.injective (by dsimp [dx]; omega)
    have hdx_lt : dx < B := by
      have hlt := hB x
      rw [hdx_eq, WithZero.exp_lt_exp] at hlt; omega
    have hdx_le_d : dx ≤ d := Finset.le_max' S_d dx (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdx_lt, x, hdx_eq⟩)
    rw [hdx_eq, WithZero.exp_le_exp]; omega
  let y_opt : maxLocalOrder D v₀ hram :=
    ⟨y₀.1 - algebraMap K (D.atFinPlace v₀) (x₀ : K),
      (maxLocalOrder D v₀ hram).sub_mem y₀.2 (locIntToMaxOrder D v₀ hram x₀).2⟩
  have hy_opt_trd' : Valued.v (quatTrd y_opt.1) ^ 2 ≤ WithZero.exp (-(d : ℤ)) := by
    by_contra! hgt
    have ht_ne : Valued.v (quatTrd y_opt.1) ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hgt; exact not_lt_of_ge zero_le hgt
    obtain ⟨gt, hgt_val⟩ := WithZero.ne_zero_iff_exists.mp ht_ne
    let st : ℤ := -(Multiplicative.toAdd gt)
    have hvt_exp : Valued.v (quatTrd y_opt.1) = WithZero.exp (-st) := by
      rw [← hgt_val]; dsimp [st]; rw [neg_neg]; rfl
    let t' := ϖ ^ (-st) * quatTrd y_opt.1
    let n' := (ϖ ^ (-st)) ^ 2 * quatNrd y_opt.1
    have hvt' : Valued.v t' = 1 := by
      dsimp [t']
      rw [map_mul, v_varpi_zpow, neg_neg, hvt_exp, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    have hvn' : Valued.v n' < Valued.v t' ^ 2 := by
      dsimp [n']; rw [hvt', one_pow, map_mul, map_pow, v_varpi_zpow, neg_neg, hx₀]
      have hgt' := hgt
      rw [hvt_exp, ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_lt_exp] at hgt'
      rw [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, WithZero.exp_lt_one_iff]
      omega
    obtain ⟨w, hw⟩ := hensel_quad_monic v₀ hvt'.ge hvn'
    let xw : K := ϖ ^ st * w
    have hxw : xw ^ 2 - quatTrd y_opt.1 * xw + quatNrd y_opt.1 = 0 := by
      have hmul_inv : ϖ ^ st * ϖ ^ (-st) = 1 := by rw [← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero]
      dsimp [xw, t', n'] at hw ⊢
      calc (ϖ ^ st * w) ^ 2 - quatTrd y_opt.1 * (ϖ ^ st * w) + quatNrd y_opt.1
          = (ϖ ^ st) ^ 2 * (w ^ 2 - (ϖ ^ (-st) * quatTrd y_opt.1) * w + (ϖ ^ (-st)) ^ 2 * quatNrd y_opt.1) := by
              rw [mul_add, mul_sub]
              congr 1
              · congr 1
                · ring
                · rw [show (ϖ ^ st) ^ 2 * (ϖ ^ (-st) * quatTrd y_opt.1 * w) =
                      (ϖ ^ st * ϖ ^ (-st)) * ϖ ^ st * quatTrd y_opt.1 * w by ring,
                    hmul_inv, one_mul]; ring
              · rw [show (ϖ ^ st) ^ 2 * ((ϖ ^ (-st)) ^ 2 * quatNrd y_opt.1) =
                    (ϖ ^ st * ϖ ^ (-st)) ^ 2 * quatNrd y_opt.1 by ring,
                  hmul_inv, one_pow, one_mul]
        _ = 0 := by rw [hw, mul_zero]
    have hn0 : quatNrd (y_opt.1 - algebraMap K (D.atFinPlace v₀) xw) = 0 := by
      rw [quatNrd_sub_algebraMap]; exact hxw
    exact quatNrd_ne_zero_of_ne_zero D v₀ hram
      (sub_ne_zero.mpr fun heq ↦ hy₀_notin ((x₀ : K) + xw) (by
        rw [map_add]; exact eq_add_of_sub_eq' heq)) hn0
  exact ⟨d, x₀, hx₀, hy_opt_trd', hd_min⟩

end OrbitalMatching

end Lib.HilbertGalois.LDM
