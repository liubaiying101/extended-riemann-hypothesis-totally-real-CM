module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjHomModule
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Hyperplane Covers and Nonvanishing Monomorphisms on `ℙ^d_L`

Proves that any nonzero global section `s` of `𝒪(j)` over `ℙ^{n+1}_L` (`L` infinite) has
nonempty nonvanishing locus `W₁ = D₊(Q)` covered together with `n + 1` hyperplanes, and makes
`𝒪_P → 𝒪(j)` a monomorphism restricting to an isomorphism on `W₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

lemma proj_isIntegral (L : Type) [Field L] (n : ℕ) :
    IsIntegral (Proj (homogeneousSubmodule L (Fin (n + 2) → L))) :=
  have : IsDomain (SymmetricAlgebra L (Fin (n + 2) → L)) :=
    (_root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun L (Fin (n + 2)))).injective.isDomain _
  Proj.isIntegral_of_isDomain _ fun hbotI ↦
    (SymmetricAlgebra.isRegular_ι_basis (Pi.basisFun L (Fin (n + 2))) 0).ne_zero
      ((Submodule.mem_bot _).mp (by
        have hmem := HomogeneousIdeal.mem_irrelevant_of_mem
          (homogeneousSubmodule L (Fin (n + 2) → L)) one_pos (projCoord_mem (L := L) 0)
        rw [hbotI] at hmem; exact hmem))

private lemma mvPoly_homog_ideal_identity {L : Type} [Field L] (m j : ℕ)
    (P : MvPolynomial (Fin m) L) (hP : P.IsHomogeneous j) (a : Fin m → L) (i₀ : Fin m) :
    MvPolynomial.C (a i₀ ^ j) * P - MvPolynomial.C (MvPolynomial.eval a P) * MvPolynomial.X i₀ ^ j ∈
      Ideal.span (Set.range fun i : Fin m ↦
        MvPolynomial.C (a i₀) * MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X i₀) := by
  let I := Ideal.span (Set.range fun i : Fin m ↦
    MvPolynomial.C (a i₀) * MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X i₀)
  let q := Ideal.Quotient.mk I
  have hq_var (i : Fin m) :
      q (MvPolynomial.C (a i₀) * MvPolynomial.X i) =
        q (MvPolynomial.C (a i) * MvPolynomial.X i₀) := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [Finset.mul_sum, map_sum]
  have hrhs : q (MvPolynomial.C (MvPolynomial.eval a P) * MvPolynomial.X i₀ ^ j) =
      ∑ c ∈ P.support, q (MvPolynomial.C (P.coeff c * ∏ i, a i ^ c i) * MvPolynomial.X i₀ ^ j) := by
    rw [MvPolynomial.eval_eq', map_sum, Finset.sum_mul, map_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hdeg : ∑ i : Fin m, c i = j := by
    have := hP (MvPolynomial.mem_support_iff.mp hc)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hLHS_eq : MvPolynomial.C (a i₀ ^ j) * MvPolynomial.monomial c (P.coeff c) =
      MvPolynomial.C (P.coeff c) * ∏ i : Fin m, (MvPolynomial.C (a i₀) * MvPolynomial.X i) ^ c i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have ha_pow : (MvPolynomial.C (a i₀ ^ j) : MvPolynomial (Fin m) L) =
        ∏ i : Fin m, MvPolynomial.C (a i₀) ^ c i := by
      simp only [← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [ha_pow, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
  rw [hLHS_eq, map_mul, map_prod]
  have hprod : (∏ i : Fin m, q (MvPolynomial.C (a i₀) * MvPolynomial.X i) ^ c i) =
      q (MvPolynomial.C (∏ i : Fin m, a i ^ c i) * MvPolynomial.X i₀ ^ j) := by
    trans ∏ i : Fin m, q (MvPolynomial.C (a i) * MvPolynomial.X i₀) ^ c i
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [hq_var i]
    · simp only [← map_pow, ← map_prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hdeg]
  have hRHS_eq : q (MvPolynomial.C (P.coeff c * ∏ i : Fin m, a i ^ c i) * MvPolynomial.X i₀ ^ j) =
      q (MvPolynomial.C (P.coeff c)) *
        q (MvPolynomial.C (∏ i : Fin m, a i ^ c i) * MvPolynomial.X i₀ ^ j) := by
    rw [MvPolynomial.C_mul, mul_assoc, map_mul]
  rw [hRHS_eq, show (∏ i : Fin m, q ((MvPolynomial.C (a i₀) * MvPolynomial.X i) ^ c i)) =
    q (MvPolynomial.C (∏ i : Fin m, a i ^ c i) * MvPolynomial.X i₀ ^ j) from
      (Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _).trans hprod]

private lemma exists_eval_coord_ne_zero {L : Type} [Field L] [Infinite L] (m : ℕ) (hm : 0 < m)
    {j : ℕ} (P : MvPolynomial (Fin m) L) (hP : P.IsHomogeneous j) (hP0 : P ≠ 0) :
    ∃ (a : Fin m → L) (i₀ : Fin m), MvPolynomial.eval a P ≠ 0 ∧ a i₀ ≠ 0 := by
  by_cases hj : j = 0
  · subst hj
    have hc : P.coeff 0 ≠ 0 := by
      intro h0; apply hP0; ext c
      by_cases hc0 : c = 0
      · subst hc0; simpa using h0
      · by_contra hmem
        have hw := hP hmem
        have hsum : ∑ i : Fin m, c i = 0 := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
        exact hc0 (Finsupp.ext fun i ↦ Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i))
    have hev : MvPolynomial.eval (fun _ : Fin m ↦ (1 : L)) P = P.coeff 0 := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro c hc hc0
        exfalso
        have hw := hP (MvPolynomial.mem_support_iff.mp hc)
        have hsum : ∑ i : Fin m, c i = 0 := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
        exact hc0 (Finsupp.ext fun i ↦ Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i))
      · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]
    exact ⟨fun _ ↦ 1, ⟨0, hm⟩, hev.symm ▸ hc, one_ne_zero⟩
  · have hne : ∃ a : Fin m → L, MvPolynomial.eval a P ≠ 0 := by
      by_contra! h; exact hP0 (MvPolynomial.funext fun a ↦ by simp [h a])
    obtain ⟨a, ha⟩ := hne
    have h0 : MvPolynomial.eval 0 P = 0 := by
      rw [MvPolynomial.eval_eq']
      exact Finset.sum_eq_zero fun c hc ↦ by
        have hw := hP (MvPolynomial.mem_support_iff.mp hc)
        have hcs : c ≠ 0 := fun hz ↦ hj (by
          have : (Finsupp.weight 1) (0 : Fin m →₀ ℕ) = 0 := map_zero _
          rw [hz, this] at hw; exact hw.symm)
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hcs
        have hcp : (∏ x : Fin m, ((0 : Fin m → L) x) ^ c x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (zero_pow (Finsupp.mem_support_iff.mp hk))
        rw [hcp, mul_zero]
    have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ h0)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha0
    exact ⟨a, i₀, ha, hi₀⟩

lemma basicOpen_sup_hyperplanes_eq_top {L : Type} [Field L] [Infinite L] (n j : ℕ)
    (Q : homogeneousSubmodule L (Fin (n + 2) → L) j)
    (hQ : (Q : SymmetricAlgebra L (Fin (n + 2) → L)) ≠ 0) :
    ∃ (a : Fin (n + 2) → L) (i₀ : Fin (n + 2)), a i₀ ≠ 0 ∧
      Proj.basicOpen (homogeneousSubmodule L (Fin (n + 2) → L))
          (Q : SymmetricAlgebra L (Fin (n + 2) → L)) ⊔
        ⨆ (i : {i : Fin (n + 2) // i ≠ i₀}),
          Proj.basicOpen (homogeneousSubmodule L (Fin (n + 2) → L))
            (a i₀ • projCoord i.1 - a i.1 • projCoord i₀) = ⊤ := by
  let b := Pi.basisFun L (Fin (n + 2))
  let eqv := _root_.SymmetricAlgebra.equivMvPolynomial b
  let P := eqv (Q : SymmetricAlgebra L (Fin (n + 2) → L))
  have hPhom : P.IsHomogeneous j :=
    (_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff L (Fin (n + 2) → L) b j Q.1).mpr Q.2
  have hP0 : P ≠ 0 := fun h ↦ hQ (eqv.injective (h.trans (map_zero eqv).symm))
  obtain ⟨a, i₀, haQ, hai₀⟩ := exists_eval_coord_ne_zero (n + 2) (by omega) P hPhom hP0
  refine ⟨a, i₀, hai₀, top_unique fun p _ ↦ ?_⟩
  by_contra hp
  simp only [Opens.mem_sup, Opens.mem_iSup, not_or, not_exists] at hp
  have hpQ : (Q : SymmetricAlgebra L _) ∈ p.asHomogeneousIdeal := by
    by_contra h; exact hp.1 h
  have hp_lin (i : Fin (n + 2)) :
      a i₀ • projCoord i - a i • projCoord i₀ ∈ p.asHomogeneousIdeal := by
    by_cases hi : i = i₀
    · subst hi; rw [sub_self]; exact p.asHomogeneousIdeal.zero_mem
    · by_contra h; exact hp.2 ⟨i, hi⟩ h
  have hpX0 : projCoord (L := L) i₀ ∉ p.asHomogeneousIdeal := by
    intro h0
    have hall : ∀ i, p ∉ Proj.basicOpen (homogeneousSubmodule L (Fin (n + 2) → L)) (projCoord i) :=
      fun i hi ↦ hi <| by
        have hsm : algebraMap L (SymmetricAlgebra L _) (a i₀) * projCoord i ∈
            p.asHomogeneousIdeal.toIdeal := by
          have h1 := p.asHomogeneousIdeal.toIdeal.add_mem (hp_lin i)
            (p.asHomogeneousIdeal.toIdeal.mul_mem_left (algebraMap L _ (a i)) h0)
          simpa only [Algebra.smul_def, sub_add_cancel] using h1
        have h2 := p.asHomogeneousIdeal.toIdeal.mul_mem_left (algebraMap L _ (a i₀)⁻¹) hsm
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hai₀, map_one, one_mul] at h2
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_projCoord_eq_top (L := L) (n + 2)).symm ▸
      Opens.mem_top p)
    exact hall k hk
  have hid := mvPoly_homog_ideal_identity (n + 2) j P hPhom a i₀
  let pMv : Ideal (MvPolynomial (Fin (n + 2)) L) :=
    p.asHomogeneousIdeal.toIdeal.map eqv.toRingHom
  have heqv_coord (i : Fin (n + 2)) : eqv (projCoord i) = MvPolynomial.X i := by
    dsimp only [eqv, projCoord]
    rw [_root_.SymmetricAlgebra.equivMvPolynomial_ι b]
    exact Module.Basis.constr_basis b L MvPolynomial.X i
  have hI_le : Ideal.span (Set.range fun i : Fin (n + 2) ↦
      MvPolynomial.C (a i₀) * MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X i₀) ≤ pMv :=
    Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (by
      have hmap : eqv.toRingHom (a i₀ • projCoord i - a i • projCoord i₀) =
          MvPolynomial.C (a i₀) * MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X i₀ := by
        change eqv (a i₀ • projCoord i - a i • projCoord i₀) = _
        rw [_root_.map_sub, _root_.map_smul, _root_.map_smul, heqv_coord, heqv_coord,
          MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      dsimp only
      rw [← hmap]
      exact Ideal.mem_map_of_mem eqv.toRingHom (hp_lin i))
  have h1 : MvPolynomial.C (a i₀ ^ j) * P ∈ pMv :=
    pMv.mul_mem_left _ (Ideal.mem_map_of_mem _ hpQ)
  have h2 : MvPolynomial.C (MvPolynomial.eval a P) * MvPolynomial.X i₀ ^ j ∈ pMv := by
    simpa using pMv.sub_mem h1 (hI_le hid)
  have h3 : eqv (projCoord i₀ ^ j) ∈ pMv := by
    have hsm := pMv.mul_mem_left (MvPolynomial.C (MvPolynomial.eval a P)⁻¹) h2
    rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ haQ, map_one, one_mul] at hsm
    simpa only [map_pow, heqv_coord] using hsm
  have hmem : projCoord (L := L) i₀ ^ j ∈ p.asHomogeneousIdeal := by
    obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ eqv.surjective).mp h3
    rwa [← eqv.injective hy_eq]
  exact hpX0 (p.isPrime.mem_of_pow_mem j hmem)

lemma mono_of_nonvanishing_to_twisting {L : Type} [Field L] [Infinite L] (n j : ℕ)
    (s : Γ(Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) j, ⊤))
    (hs : s ≠ 0) (ψ : 𝟙_ (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Modules ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) j)
    (hψ_app : ∀ (U : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Opens)
        (r : Γ(Proj (homogeneousSubmodule L (Fin (n + 2) → L)), U)),
      ψ.app U r = r • (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) j).presheaf.map U.leTop.op s) :
    let Oj := twistingSheafInv (L := L) (d := n + 1) (j : ℤ)
    let W₁ := Oj.obj.nonvanishingLocus s
    Mono ψ ∧ IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map ψ) := by
  intro Oj W₁
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  obtain ⟨Q, hQs⟩ :=
    (homogeneousSubmoduleLinearEquivTwistingSheafTop j (Pi.basisFun L (Fin (n + 2)))).surjective s
  rw [homogeneousSubmoduleLinearEquivTwistingSheafTop_apply] at hQs
  have hQ0 : (Q : SymmetricAlgebra L (Fin (n + 2) → L)) ≠ 0 := fun h ↦ hs <| by
    have hQeq : Q = 0 := Subtype.ext h
    rw [← hQs, hQeq, map_zero]
  obtain ⟨a, i₀, _, hcov⟩ := basicOpen_sup_hyperplanes_eq_top n j Q hQ0
  have hW₁_eq : W₁ = Proj.basicOpen 𝒜 (Q : SymmetricAlgebra L (Fin (n + 2) → L)) := by
    dsimp only [W₁, Oj, twistingSheafInv]
    rw [← hQs]
    exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (_root_.SymmetricAlgebra.ι L _) (ι_mem_homogeneousSubmodule L _)
      (iSup_basicOpen_ι_eq_top L _ id (by simp)) j Q
  have : IsIntegral (Proj 𝒜) := proj_isIntegral L n
  have hW₁_ne : Nonempty W₁ := by
    by_contra hne
    have hbot : W₁ = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ ↦ hne ⟨⟨x, hx⟩⟩)
    rw [← hW₁_eq, hbot, bot_sup_eq] at hcov
    let ι : Type := {i : Fin (n + 2) // i ≠ i₀}
    have : Nontrivial (Fin (n + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j₀, hj₀⟩ := exists_ne i₀
    let : Nonempty ι := ⟨⟨j₀, hj₀⟩⟩
    let U : ι → (Proj 𝒜).Opens := fun i ↦
      Proj.basicOpen 𝒜 (a i₀ • projCoord i.1 - a i.1 • projCoord i₀)
    have hU_aff : ∀ i ∈ (Finset.univ : Finset ι), IsAffineOpen (U i) := fun i _ ↦
      Proj.isAffineOpen_basicOpen 𝒜 _ (sub_mem (Submodule.smul_mem _ _ (projCoord_mem _))
        (Submodule.smul_mem _ _ (projCoord_mem _))) one_pos
    have : (Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ))).IsQuasicoherent := inferInstance
    have hsub := subsingleton_cohomology_of_isAffineOpen_of_card_le
      (Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ))) Finset.univ_nonempty U hU_aff
      (by rw [Finset.sup_univ_eq_iSup]; exact hcov) (n + 1)
      (by simp [ι, Fintype.card_subtype_compl])
    have hnt := (Pi.basisFun L (Fin (n + 2))).nontrivial_cohomology_top_twistingSheaf_of_le_neg_card
      (by rw [Fintype.card_fin]) (m := -((n + 2 : ℕ) : ℤ)) le_rfl
    exact false_of_nontrivial_of_subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ))) (n + 1))
  have hIsoW₁ : IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map ψ) := by
    refine isIso_restrictFunctor_map_of_isIso_app ψ W₁ fun V hV ↦ ?_
    refine (ConcreteCategory.isIso_iff_bijective (ψ.app V)).mpr ?_
    change V ≤ (Proj.twistingSheaf 𝒜 ↑j).nonvanishingLocus s at hV
    have hle : V ≤ (Proj.twistingSheaf 𝒜 ↑j).nonvanishingLocus ((Proj.twistingSheaf 𝒜 ↑j).presheaf.map V.leTop.op s) := by
      rw [nonvanishingLocus_map]; exact le_inf le_rfl hV
    have heq : ⇑(ψ.app V) = fun r : Γ(Proj 𝒜, V) ↦ r • (Proj.twistingSheaf 𝒜 ↑j).presheaf.map V.leTop.op s :=
      funext fun r ↦ hψ_app V r
    rw [heq]
    exact ⟨injective_smul_of_le_nonvanishingLocus hle, surjective_smul_of_le_nonvanishingLocus hle⟩
  have hmono : Mono ψ := ⟨fun {Z} f g hfg ↦ by
    ext U x
    rcases U.carrier.eq_empty_or_nonempty with hU | hU
    · have : Subsingleton Γ(𝟙_ (Proj 𝒜).Modules, U) :=
        CommRingCat.subsingleton_of_isTerminal ((Proj 𝒜).sheaf.isTerminalOfEqEmpty (SetLike.ext' hU))
      exact Subsingleton.elim _ _
    · have hUW₁ : Nonempty (U ⊓ W₁ : (Proj 𝒜).Opens) :=
        let ⟨y, hy⟩ := nonempty_preirreducible_inter U.isOpen W₁.isOpen hU (Set.nonempty_coe_sort.mp hW₁_ne)
        ⟨⟨y, hy⟩⟩
      refine map_injective_of_isIntegral (Proj 𝒜) (homOfLE inf_le_left : U ⊓ W₁ ⟶ U) ?_
      have hres : ψ.app (U ⊓ W₁) ((Proj 𝒜).presheaf.map (homOfLE inf_le_left).op (f.app U x)) =
          ψ.app (U ⊓ W₁) ((Proj 𝒜).presheaf.map (homOfLE inf_le_left).op (g.app U x)) := by
        have hf := f.naturality_apply (homOfLE (inf_le_left : U ⊓ W₁ ≤ U)) x
        have hg := g.naturality_apply (homOfLE (inf_le_left : U ⊓ W₁ ≤ U)) x
        have hψf := congrArg (fun k : Z ⟶ Proj.twistingSheaf 𝒜 ↑j ↦
          k.app (U ⊓ W₁) (Z.presheaf.map (homOfLE (inf_le_left : U ⊓ W₁ ≤ U)).op x)) hfg
        rw [Hom.comp_app (φ := f) (ψ := ψ), Hom.comp_app (φ := g) (ψ := ψ),
          ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hf, hg] at hψf
        exact hψf
      have : IsIso (ψ.app (U ⊓ W₁)) := isIso_app_of_isIso_restrict ψ hIsoW₁ inf_le_right
      have hinj : Function.Injective (ψ.app (U ⊓ W₁)) :=
        (ConcreteCategory.isIso_iff_bijective _).mp this |>.1
      exact hinj hres⟩
  exact ⟨hmono, hIsoW₁⟩

section TwistingHom

attribute [local instance] baseHomModule

def twistLeftIso {L : Type} [Field L] (n : ℕ) (m : ℤ) :
    𝟙_ (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Modules ≅
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⊗
        Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m) :=
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  Proj.unitIsoTwistingSheafZero 𝒜 ≪≫
    eqToIso (congrArg (Proj.twistingSheaf 𝒜) (add_neg_cancel m).symm) ≪≫
    (Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι L _)
      (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp)) m (-m)).symm

def twistRightIso {L : Type} [Field L] (n : ℕ) (k m : ℤ) :
    Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k ⊗
        Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m) ≅
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (k - m) :=
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι L _)
    (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp)) k (-m) ≪≫
    eqToIso (congrArg (Proj.twistingSheaf 𝒜) (sub_eq_add_neg k m).symm)

def twistingNegIsoDual {L : Type} [Field L] (n : ℕ) (m : ℤ) :
    (twistingSheafInv (L := L) (d := n + 1) (-m)).obj ≅
      (twistingSheafInv (L := L) (d := n + 1) m).dual.obj := by
  have hp := Proj.lineBundleClass_twistingSheaf_eq_zpow
    (_root_.SymmetricAlgebra.ι L (Fin (n + 2) → L))
    (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp))
  have hp_eq (k : ℤ) :
      LineBundleClass.mk (twistingSheafInv (L := L) (d := n + 1) k) =
        (LineBundleClass.mk (twistingSheafInv (L := L) (d := n + 1) 1)) ^ k := by
    dsimp only [twistingSheafInv]; exact hp k
  have hcls : LineBundleClass.mk (twistingSheafInv (L := L) (d := n + 1) (-m)) =
      LineBundleClass.mk (twistingSheafInv (L := L) (d := n + 1) m).dual := by
    rw [← LineBundleClass.inv_mk, hp_eq (-m), hp_eq m, ← zpow_neg]
  exact (LineBundleClass.mk_eq_mk_iff.mp hcls).some

def twistHomLinearEquiv {L : Type} [Field L] (n : ℕ) (m k : ℤ) :
    (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
        Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k) ≃ₗ[L]
      Γ(Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (k - m), ⊤) := by
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  let P := Proj 𝒜
  let Om : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩
  let OmDual : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 (-m), inferInstance⟩
  let Ok : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 k, inferInstance⟩
  let Od : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 (k - m), inferInstance⟩
  let e1 : 𝟙_ P.Modules ≅ Om.obj ⊗ OmDual.obj := twistLeftIso (L := L) n m
  let e2 : Ok.obj ⊗ OmDual.obj ≅ Od.obj := twistRightIso (L := L) n k m
  let f1 : (Om.obj ⟶ Ok.obj) →ₗ[L] (𝟙_ P.Modules ⟶ Od.obj) :=
    { toFun φ := e1.hom ≫ (φ ▷ OmDual.obj) ≫ e2.hom
      map_add' φ ψ := by
        rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' r φ := by
        rw [RingHom.id_apply, baseHomModule_smul_def, baseHomModule_smul_def,
          comp_whiskerRight,
          globalSectionsSmul_whiskerRight Ok.obj OmDual.obj (baseRingToGlobalSections L P r),
          Category.assoc, Category.assoc, globalSectionsSmul_naturality e2.hom _]
        simp only [Category.assoc] }
  have hf1_bij : Function.Bijective f1 := by
    let E := InvertibleSheaf.tensorRightDualEquivalence Om
    let eD : OmDual.obj ≅ Om.dual.obj := twistingNegIsoDual (L := L) n m
    let cIso : (Om.obj ⊗ OmDual.obj ⟶ Ok.obj ⊗ OmDual.obj) ≃
        (Om.obj ⊗ Om.dual.obj ⟶ Ok.obj ⊗ Om.dual.obj) :=
      { toFun g := (whiskerLeftIso Om.obj eD.symm).hom ≫ g ≫ (whiskerLeftIso Ok.obj eD).hom
        invFun g := (whiskerLeftIso Om.obj eD).hom ≫ g ≫ (whiskerLeftIso Ok.obj eD.symm).hom
        left_inv g := by
          simp only [Category.assoc, whiskerLeftIso_hom, Iso.symm_hom,
            ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
            Category.id_comp, Category.comp_id]
        right_inv g := by
          simp only [Category.assoc, whiskerLeftIso_hom, Iso.symm_hom,
            ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
            Category.id_comp, Category.comp_id] }
    have hE : Function.Bijective (fun φ : Om.obj ⟶ Ok.obj ↦ φ ▷ Om.dual.obj) := by
      have hff : Function.Bijective (E.functor.map (X := Om.obj) (Y := Ok.obj)) :=
        (E.fullyFaithfulFunctor.homEquiv (X := Om.obj) (Y := Ok.obj)).bijective
      rw [InvertibleSheaf.tensorRightDualEquivalence_functor] at hff; exact hff
    have hcomp : ⇑cIso ∘ (fun φ : Om.obj ⟶ Ok.obj ↦ φ ▷ OmDual.obj) =
        (fun φ : Om.obj ⟶ Ok.obj ↦ φ ▷ Om.dual.obj) := funext fun φ ↦ by
      dsimp [cIso]
      rw [whiskerLeftIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    have hwh_bij : Function.Bijective (fun φ : Om.obj ⟶ Ok.obj ↦ φ ▷ OmDual.obj) :=
      (Function.Bijective.of_comp_iff' cIso.bijective _).mp (hcomp.symm ▸ hE)
    let cIso2 : (Om.obj ⊗ OmDual.obj ⟶ Ok.obj ⊗ OmDual.obj) ≃ (𝟙_ P.Modules ⟶ Od.obj) :=
      { toFun g := e1.hom ≫ g ≫ e2.hom, invFun h := e1.inv ≫ h ≫ e2.inv
        left_inv g := by simp
        right_inv h := by simp }
    exact cIso2.bijective.comp hwh_bij
  exact (LinearEquiv.ofBijective f1 hf1_bij).trans (unitHomEquivGlobalSections L Od.obj)

end TwistingHom

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
