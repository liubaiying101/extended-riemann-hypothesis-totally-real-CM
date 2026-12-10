module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossOrbitIdealRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitDiamondRep
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLin
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Totally-Positive Scalar Cross-Orbit Matrix Relation (`GlobalEval/CrossTotPos`)

Refines `CrossOrbitIdealRel.exists_crossOrbitIdealRel` at `j = (1, q)` to expose the explicit
totally positive scalar decomposition `γ = scalar λ * orbitRep P 𝔫 c₀ q * orbDiaMat U c₀ 1`
with `NumberField.IsTotallyPositive (λ : F)`, ensuring exact `+1` weight-1 automorphy factor sign
across all narrow classes `c, c'` in `DiamondEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.GlobalNumberFields TauCeti.HilbertModular TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section CrossTotPos

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime]

private lemma exists_diaRep_orbitRep_totPos (p : ℕ) [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (c₀ : NarrowClassGroup F) (q : OrbitQ 𝔫) :
    ∃ (a_s : Fˣ) (d_q : NarrowRayClassGroup 𝔫) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      NumberField.IsTotallyPositive (a_s : F) ∧ u ∈ K1 𝔫 ∧
      let ρ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) a_s * orbitRep P 𝔫 c₀ q
      ρ' ∈ GL2Plus F ∧
      (∀ τ : HilbertHalfSpace F, ρ' • τ = orbitRep P 𝔫 c₀ q • τ) ∧
      let 𝔟_q : idealsPrimeTo (narrowRayModulus 𝔫) := diaIdealsPrimeTo p 𝔫 d_q
      componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔟_q) =
        diagEmb ρ'⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u := by
  obtain ⟨hρ, 𝔞, u₀, hu₀, _, heq⟩ := orbitRep_spec P 𝔫 c₀ q
  let d_q := rayClassMk (narrowRayModulus 𝔫) 𝔞
  let 𝔟' : idealsPrimeTo (narrowRayModulus 𝔫) := diaIdealsPrimeTo p 𝔫 d_q
  have h𝔟' : rayClassMk (narrowRayModulus 𝔫) 𝔟' = d_q := by
    dsimp only [𝔟', diaIdealsPrimeTo]; rw [← idealClass_apply]; exact idealClass_diaRep p 𝔫 d_q
  have hray : 𝔟' * 𝔞⁻¹ ∈ ray (narrowRayModulus 𝔫) := by
    rw [← rayClassMk_eq_one_iff, map_mul, map_inv, h𝔟', mul_inv_cancel]
  obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hray
  let a : congruenceSubgroup (narrowRayModulus 𝔫) := ⟨x⁻¹, inv_mem (mem_congruenceSubgroup.mpr hx)⟩
  have ha_pos : NumberField.IsTotallyPositive ((a : Fˣ) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w _
    exact (isCongrOne_iff.mp (mem_congruenceSubgroup.mp a.2)).2 ⟨w, IsTotallyReal.isReal w⟩
      (by simp [narrowRayModulus, mem_narrowModulus_infinitePart])
  let s_gl : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  have hs_mem : s_gl ∈ posCongrScalarSubgroup 𝔫 := ⟨a, rfl⟩
  have hs_pos : s_gl ∈ GL2Plus F := (posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs_mem).1
  let ρ' : GL (Fin 2) F := s_gl * orbitRep P 𝔫 c₀ q
  have ha_id : rayHom (narrowRayModulus 𝔫) a⁻¹ = 𝔟' * 𝔞⁻¹ := by
    apply Subtype.ext; apply Units.ext; simpa [a] using hxI
  let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
  let err : 𝔸ᶠ[𝓞 F, F]ˣ :=
    (primeToIdele 𝔫 𝔟')⁻¹ * (primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))
  have herr_K1 : scalarGL err⁻¹ ∈ K1 𝔫 := by
    refine scalarGL_mem_K1_of_idele_one 𝔫 ?_ fun v hv ↦ ?_
    · rw [map_inv, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele,
        toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, ha_id]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_comm 𝔟'.1 (𝔞.1)⁻¹, ← mul_assoc 𝔞.1, mul_inv_cancel, one_mul, inv_mul_cancel, inv_one]
    · rw [coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
        Units.val_mul, FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 𝔟' hv,
        primeToIdele_apply_eq_one 𝔫 𝔞 hv, primeToIdele_apply_eq_one 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹) hv]
      simp
  let u_s : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := scalarGL (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))
  have hu_s : u_s ∈ K1 𝔫 := scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a
  have hdiag_s : diagEmb s_gl⁻¹ = scalarGL a_ad⁻¹ := by
    rw [map_inv, map_inv]; congr 1; apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [s_gl, diagEmb, scalarGL, a_ad, unitEmbedding, Matrix.GeneralLinearGroup.scalar]
  have hprod : scalarGL (primeToIdele 𝔫 𝔟') =
      scalarGL (primeToIdele 𝔫 𝔞) * scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ := by
    rw [← map_mul, ← map_mul]; congr 1; dsimp only [err]
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hdiag_ρ' : diagEmb ρ'⁻¹ = diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * scalarGL a_ad⁻¹ := by
    rw [show ρ'⁻¹ = (orbitRep P 𝔫 c₀ q)⁻¹ * s_gl⁻¹ from mul_inv_rev _ _, map_mul, hdiag_s]
  refine ⟨(a : Fˣ), d_q, u₀ * u_s * scalarGL err⁻¹, ha_pos, mul_mem (mul_mem hu₀ hu_s) herr_K1,
    mul_mem hs_pos hρ, fun τ ↦ ?_, ?_⟩
  · change (s_gl * orbitRep P 𝔫 c₀ q) • τ = _; rw [mul_smul, posCongrScalar_smul_eq 𝔫 hs_mem]
  · calc componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔟')
        = (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞)) *
            scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ := by
          rw [hprod]; simp only [mul_assoc]
      _ = diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u₀ *
            scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ := by rw [heq]
      _ = diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u₀ *
            (scalarGL a_ad⁻¹ * u_s) * scalarGL err⁻¹ := by
          congr 2; dsimp only [u_s]; rw [← map_mul, inv_mul_cancel_left]
      _ = diagEmb ρ'⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * (u₀ * u_s * scalarGL err⁻¹) := by
          rw [hdiag_ρ']; simp only [mul_assoc]
          rw [← mul_assoc u₀ (scalarGL a_ad⁻¹), scalarGL_comm a_ad⁻¹ u₀, mul_assoc,
            ← mul_assoc (componentRep P (orbitClass 𝔫 c₀ q)) (scalarGL a_ad⁻¹),
            scalarGL_comm a_ad⁻¹ (componentRep P (orbitClass 𝔫 c₀ q)), mul_assoc]

/-- **Cross-component `GL₂⁺(F)` matrix, integral ideal, and totally positive scalar decomposition**
for `j = (1, q)` between `P.t c₀` and `P.t (orbitClass 𝔫 c₀ q)`. -/
theorem exists_crossOrbitIdealRel_totPos {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    let c₀ := orbitBaseClass 𝔫 o
    let c_j := orbitClass 𝔫 c₀ q
    ∃ (γ : GL (Fin 2) F) (𝔞 : Ideal (𝓞 F)),
      γ ∈ GL2Plus F ∧ 𝔞 ≠ ⊥ ∧
      (∀ {W : Scheme.{0}} (_sW : W ⟶ Spec (.of U.G.OGlob)),
        IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(W, ⊤))) ∧
      (∀ τ : HilbertHalfSpace F, γ • τ = orbitElem U.G 𝔫 c₀ 1 q • τ) ∧
      (∀ v : Fin 2 → F,
        v ∈ polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) ↔
          v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
            𝔞 • polarizationLattice ((P.t c_j) : FractionalIdeal (𝓞 F)⁰ F)) ∧
      ∃ lam : Fˣ, NumberField.IsTotallyPositive (lam : F) ∧
        γ = Matrix.GeneralLinearGroup.scalar (Fin 2) lam * orbitRep P 𝔫 c₀ q * orbDiaMat U c₀ 1 := by
  intro c₀ c_j
  obtain ⟨a_s, d_q, u_q, ha_s_pos, hu_q, hρ', hρ'_smul, hρ'_eq⟩ :=
    exists_diaRep_orbitRep_totPos (P := P) p c₀ q
  let ρ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) a_s * orbitRep P 𝔫 c₀ q
  dsimp only at hρ' hρ'_smul hρ'_eq
  let 𝔟_q_fr : idealsPrimeTo (narrowRayModulus 𝔫) := diaIdealsPrimeTo p 𝔫 d_q
  let 𝔟_q : Ideal (𝓞 F) := diaRep p 𝔫 d_q
  have h𝔟_q_ne : 𝔟_q ≠ ⊥ := diaRep_ne_bot p 𝔫 d_q
  let N_q : ℕ := Ideal.absNorm 𝔟_q
  have hNq0 : N_q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔟_q_ne
  obtain ⟨𝔟_q', h𝔟_q'_eq⟩ : 𝔟_q ∣ Ideal.span {(N_q : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem 𝔟_q).mpr (Ideal.absNorm_mem 𝔟_q))
  have h𝔟_q'_ne : 𝔟_q' ≠ ⊥ := fun h ↦
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hNq0)) (by rw [h𝔟_q'_eq, h, Ideal.mul_bot])
  let γ_g_sub := orbDiaSub U c₀ 1; let γ_g := orbDiaMat U c₀ 1
  let 𝔟_g : Ideal (𝓞 F) := orbDiaIdeal U c₀ 1
  let 𝔟_g_fr : idealsPrimeTo (narrowRayModulus 𝔫) := orbDiaIdealsPrimeTo U c₀ 1
  have h𝔟_g_ne : 𝔟_g ≠ ⊥ := orbDiaIdeal_ne_bot U c₀ 1
  obtain ⟨u_g, hu_g, heq_g⟩ := Classical.choose_spec γ_g_sub.2.2
  have h𝔟g_ch : Classical.choose γ_g_sub.2.2 = 𝔟_g_fr := diamondOrbitIdeal_orbDiaSub U c₀ 1
  have heq_g' : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔟_g_fr) =
      diagEmb γ_g⁻¹ * componentRep P c₀ * u_g := by
    simpa only [γ_g_sub, γ_g, orbDiaMat, h𝔟g_ch] using heq_g
  let γ₀ : GL (Fin 2) F := ρ' * γ_g
  have hγ₀ : γ₀ ∈ GL2Plus F := mul_mem hρ' (orbDiaMat_mem_GL2Plus U c₀ 1)
  have hγ₀_smul : ∀ τ : HilbertHalfSpace F, γ₀ • τ = orbitElem U.G 𝔫 c₀ 1 q • τ := fun τ ↦ by
    dsimp only [γ₀, orbitElem]
    rw [gl2_mul_smul, hρ'_smul, gl2_mul_smul, orbDiaMat_smul_eq, inv_one]
  let s_q : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔟_q_fr; let s_g : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔟_g_fr
  let s' : 𝔸ᶠ[𝓞 F, F]ˣ := s_q * s_g
  have hρ'_eq' : componentRep P c₀ * scalarGL s_q = diagEmb ρ'⁻¹ * componentRep P c_j * u_q := hρ'_eq
  have h_adel : diagEmb γ₀ * componentRep P c₀ = componentRep P c_j * (u_q * u_g) * (scalarGL s')⁻¹ := by
    have hcomp : diagEmb γ_g⁻¹ * componentRep P c₀ * u_g =
        diagEmb γ₀⁻¹ * componentRep P c_j * (u_q * u_g) * (scalarGL s_q)⁻¹ := by
      have h1 : componentRep P c₀ = diagEmb ρ'⁻¹ * componentRep P c_j * u_q * (scalarGL s_q)⁻¹ := by
        have h := congrArg (· * (scalarGL s_q)⁻¹) hρ'_eq'
        simpa only [mul_assoc, mul_inv_cancel, mul_one] using h
      conv_lhs => rw [h1]
      have hdiag : diagEmb γ_g⁻¹ * diagEmb ρ'⁻¹ = diagEmb γ₀⁻¹ := by
        rw [← map_mul, show γ₀⁻¹ = γ_g⁻¹ * ρ'⁻¹ from mul_inv_rev _ _]
      simp only [← mul_assoc]; rw [hdiag]
      have hsc_comm : (scalarGL s_q)⁻¹ * u_g = u_g * (scalarGL s_q)⁻¹ := by
        rw [← map_inv]; exact (scalarGL_comm s_q⁻¹ u_g).symm
      rw [mul_assoc _ (scalarGL s_q)⁻¹ u_g, hsc_comm]; simp only [mul_assoc]
    have h2 : componentRep P c₀ * scalarGL s_g =
        diagEmb γ₀⁻¹ * componentRep P c_j * (u_q * u_g) * (scalarGL s_q)⁻¹ := heq_g'.trans hcomp
    have h3 := congrArg (fun z ↦ diagEmb γ₀ * z * (scalarGL s_g)⁻¹) h2
    have hL : diagEmb γ₀ * (componentRep P c₀ * scalarGL s_g) * (scalarGL s_g)⁻¹ =
        diagEmb γ₀ * componentRep P c₀ := by simp [mul_assoc]
    have hR : diagEmb γ₀ * (diagEmb γ₀⁻¹ * componentRep P c_j * (u_q * u_g) * (scalarGL s_q)⁻¹) *
          (scalarGL s_g)⁻¹ = componentRep P c_j * (u_q * u_g) * (scalarGL s')⁻¹ := by
      have hm : (scalarGL s_q)⁻¹ * (scalarGL s_g)⁻¹ = (scalarGL s')⁻¹ := by
        rw [← mul_inv_rev, ← map_mul, show s_g * s_q = s' from mul_comm s_g s_q]
      simp only [mul_assoc, hm]
      rw [← mul_assoc (diagEmb γ₀) (diagEmb γ₀⁻¹), ← map_mul, mul_inv_cancel, map_one, one_mul]
    exact hL.symm.trans (h3.trans hR)
  have hdet_q : (P.t c₀)⁻¹ * (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2 =
      toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det * (P.t c_j)⁻¹ := by
    let g := componentRep P c₀ * scalarGL s_q
    have hdet1 : toFractionalIdeal g.det =
        toFractionalIdeal (P.ϖ c₀) * (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2 := by
      have h1 : g.det = P.ϖ c₀ * s_q ^ 2 := by
        simp only [g, map_mul, componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, scalarGL,
          Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
      rw [h1, map_mul, map_pow, toFractionalIdeal_primeToIdele]
    have hdet2 : toFractionalIdeal g.det =
        toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det * toFractionalIdeal (P.ϖ c_j) := by
      have h1 : g.det = unitEmbedding (𝓞 F) F ρ'⁻¹.det * P.ϖ c_j * u_q.det := by
        dsimp only [g]; rw [hρ'_eq']
        simp only [map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, componentRep,
          diagGL, TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, unitEmbedding]
      have hu1 : toFractionalIdeal u_q.det = 1 :=
        (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge (det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu_q)
      rw [h1, map_mul, map_mul, toFractionalIdeal_unitEmbedding, hu1, mul_one]
    let diffInv : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
      (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), mem_nonZeroDivisors_of_ne_zero (by
        simpa [Ideal.zero_eq_bot] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))⟩)⁻¹
    have hpol (x : NarrowClassGroup F) : toFractionalIdeal (P.ϖ x) = (P.t x)⁻¹ * diffInv := by
      rw [P.toFractionalIdeal_ϖ x]; apply Units.ext
      rw [coe_polarizationCoordinateIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0,
        coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F), inv_inv]
    have hrel := hdet1.symm.trans hdet2; rw [hpol c₀, hpol c_j] at hrel
    exact mul_right_cancel (b := diffInv) (by rw [mul_right_comm, mul_assoc (toPrincipalIdeal _ _ _)]; exact hrel)
  let mu : Fˣ := ρ'.det * Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0)
  have hmu_pos : NumberField.IsTotallyPositive (mu : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hd : 0 < realEmb w (ρ'.det : F) := NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hρ') w hw
    have hn : (0 : ℝ) < N_q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNq0)
    change 0 < realEmb w ((ρ'.det : F) * (N_q : F)); rw [map_mul, map_natCast]; exact mul_pos hd hn
  let γ : GL (Fin 2) F := (Matrix.GeneralLinearGroup.scalar (Fin 2) mu)⁻¹ * γ₀
  have hγ : γ ∈ GL2Plus F := mul_mem (inv_mem (scalarGLF_mem_GL2Plus mu)) hγ₀
  have hγ_smul : ∀ τ : HilbertHalfSpace F, γ • τ = orbitElem U.G 𝔫 c₀ 1 q • τ := fun τ ↦ by
    rw [show γ = Matrix.GeneralLinearGroup.scalar (Fin 2) mu⁻¹ * γ₀ by simp [γ, map_inv],
      scalarGLF_mul_smul, hγ₀_smul]
  let 𝔞 : Ideal (𝓞 F) := 𝔟_q' * 𝔟_g
  have h𝔞_ne : 𝔞 ≠ ⊥ := mul_ne_zero h𝔟_q'_ne h𝔟_g_ne
  have hN_unit : ∀ {W : Scheme.{0}} (sW : W ⟶ Spec (.of U.G.OGlob)),
      IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(W, ⊤)) := fun {W} sW ↦ by
    have hNq_u : IsUnit (N_q : Γ(W, ⊤)) := isUnit_absNorm_diaRep_over_OGlob U sW d_q
    have hNg_u : IsUnit ((Ideal.absNorm 𝔟_g : ℕ) : Γ(W, ⊤)) := isUnit_absNorm_orbDiaIdeal_over_OGlob U c₀ sW 1
    have hdvd_q' : Ideal.absNorm 𝔟_q' ∣ N_q ^ Module.finrank ℚ F := by
      have hmul : N_q * Ideal.absNorm 𝔟_q' = N_q ^ Module.finrank ℚ F := by
        calc N_q * Ideal.absNorm 𝔟_q' = Ideal.absNorm (𝔟_q * 𝔟_q') := (map_mul Ideal.absNorm _ _).symm
          _ = Ideal.absNorm (Ideal.span {(N_q : 𝓞 F)}) := congrArg Ideal.absNorm h𝔟_q'_eq.symm
          _ = N_q ^ Module.finrank ℚ F := by
              rw [Ideal.absNorm_span_singleton, show ((N_q : 𝓞 F)) = algebraMap ℤ (𝓞 F) (N_q : ℤ) by simp,
                Algebra.norm_algebraMap]; simp [NumberField.RingOfIntegers.rank F]
      exact ⟨N_q, by rw [← hmul, mul_comm]⟩
    have hNq'_u : IsUnit ((Ideal.absNorm 𝔟_q' : ℕ) : Γ(W, ⊤)) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd_q')
        (by simpa [Nat.cast_pow] using hNq_u.pow (Module.finrank ℚ F))
    rw [show 𝔞 = 𝔟_q' * 𝔟_g from rfl, map_mul, Nat.cast_mul]; exact hNq'_u.mul hNg_u
  have hγ_inv : (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = (mu : F) • (γ₀⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : γ⁻¹ = γ₀⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) mu := by simp [γ]
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) mu : Matrix (Fin 2) (Fin 2) F) =
        (mu : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      change algebraMap F (Matrix (Fin 2) (Fin 2) F) (mu : F) = _; rw [Algebra.algebraMap_eq_smul_one]
    rw [← Matrix.coe_units_inv, h1, Units.val_mul, hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.coe_units_inv]
  let t : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F mu * (P.ϖ c₀ * (P.ϖ c_j)⁻¹ * s')
  let 𝔞_u : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞_ne⟩
  have ht_id : toFractionalIdeal t = 𝔞_u := by
    apply Units.ext
    have hmu_id : toFractionalIdeal (unitEmbedding (𝓞 F) F mu) =
        toPrincipalIdeal (𝓞 F) F ρ'.det *
          toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0)) := by
      rw [toFractionalIdeal_unitEmbedding, map_mul]
    have hc_id : toFractionalIdeal (P.ϖ c₀ * (P.ϖ c_j)⁻¹) = (P.t c₀)⁻¹ * P.t c_j := by
      let diffInv : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
        (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), mem_nonZeroDivisors_of_ne_zero (by
          simpa [Ideal.zero_eq_bot] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))⟩)⁻¹
      have hpol (x : NarrowClassGroup F) : toFractionalIdeal (P.ϖ x) = (P.t x)⁻¹ * diffInv := by
        rw [P.toFractionalIdeal_ϖ x]; apply Units.ext
        rw [coe_polarizationCoordinateIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0,
          coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F), inv_inv]
      rw [map_mul, map_inv, hpol c₀, hpol c_j, mul_inv, inv_inv]; simp [mul_assoc, mul_left_comm, mul_comm]
    have hs'_id : toFractionalIdeal s' =
        (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * (𝔟_g_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
      rw [show s' = s_q * s_g from rfl, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele]
    have hdet_q' : (P.t c₀)⁻¹ * P.t c_j =
        toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det * ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2)⁻¹ := by
      calc (P.t c₀)⁻¹ * P.t c_j
          = ((P.t c₀)⁻¹ * (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2) * P.t c_j *
              ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2)⁻¹ := by
              rw [mul_right_comm (P.t c₀)⁻¹, mul_assoc, mul_inv_cancel, mul_one]
        _ = (toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det * (P.t c_j)⁻¹) * P.t c_j *
              ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2)⁻¹ := by rw [hdet_q]
        _ = toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det *
              ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2)⁻¹ := by
              rw [mul_assoc (toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det), inv_mul_cancel, mul_one]
    have hdet_inv : toPrincipalIdeal (𝓞 F) F ρ'.det * toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    have hprod_u : toFractionalIdeal t =
        (toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0)) *
          (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹) * (𝔟_g_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
      rw [show t = unitEmbedding (𝓞 F) F mu * ((P.ϖ c₀ * (P.ϖ c_j)⁻¹) * s') from rfl,
        map_mul, hmu_id, map_mul (toFractionalIdeal) (P.ϖ c₀ * (P.ϖ c_j)⁻¹) s', hc_id, hs'_id, hdet_q']
      calc (toPrincipalIdeal (𝓞 F) F ρ'.det *
              toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0))) *
            (toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det * ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2)⁻¹ *
              ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * (𝔟_g_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ)))
          = (toPrincipalIdeal (𝓞 F) F ρ'.det * toPrincipalIdeal (𝓞 F) F ρ'⁻¹.det) *
              (toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0)) *
                (((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2)⁻¹ *
                  (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ))) * (𝔟_g_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by ac_rfl
        _ = _ := by rw [hdet_inv, one_mul, sq, mul_inv, inv_mul_cancel_right]
    have hq_span : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0)) *
          (𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) = (𝔟_q' : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 : (𝔟_q : FractionalIdeal (𝓞 F)⁰ F) * (𝔟_q' : FractionalIdeal (𝓞 F)⁰ F) =
          ((toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_q : F) (Nat.cast_ne_zero.mpr hNq0)) :
              (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← FractionalIdeal.coeIdeal_mul, ← h𝔟_q'_eq, FractionalIdeal.coeIdeal_span_singleton,
          coe_toPrincipalIdeal]; rfl
      have h𝔟_fr_eq : ((𝔟_q_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
          (𝔟_q : FractionalIdeal (𝓞 F)⁰ F) := by
        dsimp only [𝔟_q_fr, diaIdealsPrimeTo, 𝔟_q, diaRep]
        rw [coe_integralIdealsAwayHom, coe_integralIdealsPrimeToInclusion]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, h𝔟_fr_eq, ← h1,
        mul_comm (𝔟_q : FractionalIdeal (𝓞 F)⁰ F), mul_assoc, mul_inv_cancel₀ (by simp [h𝔟_q_ne]), mul_one]
    have hg_eq : ((𝔟_g_fr : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔟_g : FractionalIdeal (𝓞 F)⁰ F) := by rw [orbDiaIdealsPrimeTo_coe]; rfl
    rw [hprod_u, Units.val_mul, hq_span, hg_eq, ← FractionalIdeal.coeIdeal_mul]
    dsimp only [𝔞_u]; rw [FractionalIdeal.coe_mk0]
  let u' := u_q * u_g; have hu' : u' ∈ K1 𝔫 := mul_mem hu_q hu_g
  obtain ⟨hu_int, -, -, -⟩ := mem_level1_iff.mp hu'
  obtain ⟨hu_inv_int, -, -, -⟩ := mem_level1_iff.mp ((K1 𝔫).inv_mem hu')
  have hlam_pos : NumberField.IsTotallyPositive ((mu⁻¹ * a_s : Fˣ) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    exact mul_pos (inv_pos.mpr (NumberField.isTotallyPositive_iff.mp hmu_pos w hw))
      (NumberField.isTotallyPositive_iff.mp ha_s_pos w hw)
  have hγ_decomp : γ = Matrix.GeneralLinearGroup.scalar (Fin 2) (mu⁻¹ * a_s) *
      orbitRep P 𝔫 c₀ q * orbDiaMat U c₀ 1 := by
    dsimp only [γ, γ₀, ρ', γ_g]; rw [← map_inv, map_mul]; simp only [mul_assoc]
  refine ⟨γ, 𝔞, hγ, h𝔞_ne, hN_unit, hγ_smul, fun v ↦ ?_, mu⁻¹ * a_s, hlam_pos, hγ_decomp⟩
  have hto := toAdel_moebius_eq P c₀ c_j h_adel one_ne_zero v
  have hto' : toAdel P c_j (v ᵥ* (γ₀⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
      ((P.ϖ c₀ * (P.ϖ c_j)⁻¹ * s' : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
        (toAdel P c₀ v ᵥ* ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [← Matrix.coe_units_inv γ₀]
    have h1 : toAdel P c_j (v ᵥ* ↑γ₀⁻¹) =
        ((unitEmbedding (𝓞 F) F (Units.mk0 (1 : F) one_ne_zero) * P.ϖ c₀ * (P.ϖ c_j)⁻¹ * s' :
          𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
          (toAdel P c₀ v ᵥ* ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
      simpa only [Nat.cast_one, one_smul] using hto
    rw [h1]; congr 1; exact congrArg Units.val (by simp [Units.mk0_one, map_one, one_mul, mul_assoc])
  have hto_mu : toAdel P c_j ((mu : F) • (v ᵥ* (γ₀⁻¹ : Matrix (Fin 2) (Fin 2) F))) =
      ((unitEmbedding (𝓞 F) F mu : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
        toAdel P c_j (v ᵥ* (γ₀⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
    ext i; fin_cases i <;> simp [toAdel, Pi.smul_apply, smul_eq_mul, unitEmbedding, map_mul, mul_left_comm]
  have hv_eq : toAdel P c_j (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
      (t : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₀ v ᵥ*
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [hγ_inv, Matrix.vecMul_smul, hto_mu, hto', smul_smul, ← Units.val_mul]
  have h_inv_smul : (toAdel P c₀ v ᵥ*
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) =
      ((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • toAdel P c_j (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
    rw [hv_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hvec : (∀ j, (toAdel P c₀ v ᵥ*
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j ∈ integralAdeles (𝓞 F) F) ↔
      (∀ i, toAdel P c₀ v i ∈ integralAdeles (𝓞 F) F) := by
    constructor
    · intro hx i
      have hinv : (toAdel P c₀ v ᵥ* ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ᵥ*
          (u' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = toAdel P c₀ v := by
        rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
      have hx' : ∀ j, toAdel P c₀ v 0 * ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 j +
          toAdel P c₀ v 1 * ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j ∈
          integralAdeles (𝓞 F) F := fun j ↦ by simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hx j
      rw [← hinv]; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      exact add_mem (mul_mem (hx' 0) (hu_int 0 i)) (mul_mem (hx' 1) (hu_int 1 i))
    · intro hx j; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      exact add_mem (mul_mem (hx 0) (hu_inv_int 0 j)) (mul_mem (hx 1) (hu_inv_int 1 j))
  rw [mem_polarizationLattice_iff_toAdel, ← hvec, mem_ideal_smul_polarizationLattice_iff,
    ← Matrix.coe_units_inv, h_inv_smul, Fin.forall_fin_two]
  refine and_congr ?_ ?_
  · rw [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.cons_val_zero,
      ← mem_finiteAdelicIdeal_iff t ht_id, algebraMap_mem_finiteAdelicIdeal_iff]; simp [𝔞_u]
  · have htp : toFractionalIdeal (t * P.ϖ c_j) = 𝔞_u * polarizationCoordinateIdeal (P.t c_j) := by
      rw [map_mul, ht_id, P.toFractionalIdeal_ϖ c_j]
    have hinv_tp : (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (((P.ϖ c_j)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) =
        (((t * P.ϖ c_j)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      rw [← Units.val_mul, mul_comm t⁻¹ (P.ϖ c_j)⁻¹, ← mul_inv_rev]
    rw [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc,
      hinv_tp, ← mem_finiteAdelicIdeal_iff (t * P.ϖ c_j) htp, algebraMap_mem_finiteAdelicIdeal_iff]
    simp [𝔞_u, coe_polarizationCoordinateIdeal]

end CrossTotPos

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
