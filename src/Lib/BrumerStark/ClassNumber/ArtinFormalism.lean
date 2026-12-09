module

public import Lib.BrumerStark.ClassNumber.ArtinCharSum
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.ArtinLocalEuler
import Lib.BrumerStark.ClassNumber.ChiComponent
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Artin formalism for `(∅, T)`-smoothed `L`-values (DK Lemmas 5.2 & 5.3)

* `artinFormalism_smoothedLValueT_empty`: `L_{∅,T_K}(H/K, ρ, 0) = ∏_{ψ|_{Gal(H/K)} = ρ} L_{∅,T}(H/F, ψ, 0)`.
* `card_chiComponent_tensor_eq_subgroup`: `#(O[G]_χ ⊗_{ℤ[G]} M) = #(O_χ ⊗_{ℤ[G']} M)`.
* `smoothedLValueT_baseAscent_ramified_eq_empty`: ramified Euler factors vanish for faithful `ρ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- **Artin formalism for `(∅, T)`-smoothed `L`-values at `0`** (DK Lemma 5.3, `bs-refs/dk.txt`
L1725–1726, L1755–1759): for a tower `F ⊆ K ⊆ H` (`F, K` totally real, `H` CM, `H / F` abelian)
and `T` unramified in `H / F`, for every character `ρ : Gal(H/K) →* ℂˣ`,
`L_{∅, T_K}(H/K, ρ, 0) = ∏_{ψ|_{Gal(H/K)} = ρ} L_{∅, T}(H/F, ψ, 0)`. -/
theorem artinFormalism_smoothedLValueT_empty
    (F K H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]
    [IsAbelianGalois F H] [IsAbelianGalois K H]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (ρ : (H ≃ₐ[K] H) →* ℂˣ) :
    open Classical in
    smoothedLValueT K H ∅ (primesAboveFinset F K T) ρ =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
        smoothedLValueT F H ∅ T ψ := by
  classical
  have _ := hT_unram
  have : IsAbelianGalois F K := IsAbelianGalois.tower_bot F K H
  simp only [smoothedLValueT, Finset.prod_empty, mul_one, Finset.prod_mul_distrib]
  have hL0 : New.Tower.heckeLContinued (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ) 0 =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
        New.Tower.heckeLContinued (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ) 0 := by
    let fL : ℂ → ℂ := fun s ↦ New.Tower.heckeLContinued (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ) s
    let fR : ℂ → ℂ := fun s ↦ ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
      New.Tower.heckeLContinued (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ) s
    have hhalf : ∀ s : ℂ, 1 < s.re → fL s = fR s := fun s hs ↦ by
      let eSigma : (Σ v : HeightOneSpectrum (𝓞 F), {Q // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K)}) ≃ HeightOneSpectrum (𝓞 K) :=
        { toFun := fun ⟨v, ⟨Q, hQ⟩⟩ ↦ have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ
            have _ := h.2; ⟨Q, h.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
          invFun := fun u ↦ let v : HeightOneSpectrum (𝓞 F) := ⟨u.asIdeal.under (𝓞 F), Ideal.IsPrime.under _ _, Ideal.under_ne_bot _ u.ne_bot⟩
            ⟨v, ⟨u.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mpr ⟨u.isPrime, ⟨rfl⟩⟩⟩⟩
          left_inv := fun ⟨v, ⟨Q, hQ⟩⟩ ↦ by
            have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ; have _ := h.1; have _ := h.2
            have hv : (⟨Q.under (𝓞 F), Ideal.IsPrime.under _ Q, Ideal.under_ne_bot _ (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)⟩ :
              HeightOneSpectrum (𝓞 F)) = v := HeightOneSpectrum.ext (Ideal.over_def Q v.asIdeal).symm
            exact Sigma.ext hv ((Subtype.heq_iff_coe_eq fun Q' ↦ by dsimp only; rw [show Ideal.under (𝓞 F) Q = v.asIdeal from congrArg HeightOneSpectrum.asIdeal hv]).mpr rfl)
          right_inv := fun u ↦ HeightOneSpectrum.ext rfl }
      have hLHS : HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦ ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff Q *
            (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) (fL s) := by
        have hL_prod : HasProd (fun u : HeightOneSpectrum (𝓞 K) ↦
            ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff u.asIdeal *
              (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))⁻¹) (fL s) := by
          have hgp := GroundTheory.Global.HeckeCharacter.LFunction_hasProd_all
            (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)) hs
          rw [← GroundTheory.Global.HeckeCharacter.continuedLFunction_eq _ hs] at hgp
          simpa [fL, New.Tower.heckeLContinued] using hgp
        refine HasProd.sigma ((Equiv.hasProd_iff eSigma).mpr hL_prod) fun v ↦ ?_
        rw [← show (∏ c : {Q // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K)}, _) = ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K), _ from
          (Finset.prod_coe_sort (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K)) _)]
        exact hasProd_fintype _
      have hRHS : HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦ ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) (fR s) := hasProd_prod fun ψ _ ↦ by
        change HasProd _ (GroundTheory.Global.HeckeCharacter.continuedLFunction _ _)
        simpa [GroundTheory.Global.HeckeCharacter.continuedLFunction_eq _ hs] using
          GroundTheory.Global.HeckeCharacter.LFunction_hasProd_all (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)) hs
      have heq_v : (fun v : HeightOneSpectrum (𝓞 F) ↦ ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff Q *
            (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) =
          (fun v : HeightOneSpectrum (𝓞 F) ↦ ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) := funext fun v ↦ by
        obtain ⟨hnorm, hloc⟩ := local_euler_tower_eq F K H v ρ
        simp_rw [Finset.prod_inv_distrib]; congr 1
        refine Eq.trans (Finset.prod_congr rfl fun Q hQ ↦ ?_) (hloc ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
        have hpow_s : ((Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDegIn (𝓞 K) : ℕ) : ℂ) ^ (-s) = ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ v.asIdeal.inertiaDegIn (𝓞 K) := by
          induction v.asIdeal.inertiaDegIn (𝓞 K) with
          | zero => simp
          | succ n hn => rw [pow_succ', Nat.cast_mul, pow_succ', ← hn]; simpa [Complex.ofReal_natCast] using Complex.ofReal_mul_cpow (Nat.cast_nonneg _) _ (-s)
        rw [← hpow_s, ← hnorm Q hQ]
      exact HasProd.unique (heq_v ▸ hLHS) hRHS
    exact (New.Tower.heckeLContinued_differentiableOn _ _).analyticOnNhd isOpen_compl_singleton |>.eqOn_of_preconnected_of_eventuallyEq
      ((DifferentiableOn.fun_finsetProd fun _ _ ↦ New.Tower.heckeLContinued_differentiableOn _ _).analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank (by norm_num [rank_real_complex]) 1).isPreconnected (by norm_num : (2 : ℂ) ≠ 1)
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) hhalf) (by norm_num : (0 : ℂ) ≠ 1)
  have hT_eq : (∏ u ∈ primesAboveFinset F K T, ((1 : ℂ) - (Ideal.absNorm u.asIdeal : ℂ) *
        if (galCharToHecke K H ρ).IsUnramifiedAt u then (galCharToHecke K H ρ).localValue u else 0)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ), ∏ v ∈ T,
        ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) * if (galCharToHecke F H ψ).IsUnramifiedAt v then (galCharToHecke F H ψ).localValue v else 0) := by
    let eT : (Σ v : {v : HeightOneSpectrum (𝓞 F) // v ∈ T}, {Q : Ideal (𝓞 K) // Q ∈ IsDedekindDomain.primesOverFinset v.1.asIdeal (𝓞 K)}) ≃
        {u : HeightOneSpectrum (𝓞 K) // u ∈ primesAboveFinset F K T} :=
      { toFun := fun ⟨⟨v, hv⟩, ⟨Q, hQ⟩⟩ ↦ have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ
          have _ := h.2; ⟨⟨Q, h.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, (mem_primesAboveFinset_iff F K T _).mpr ⟨v, hv, h.2⟩⟩
        invFun := fun ⟨u, hu⟩ ↦ let v : HeightOneSpectrum (𝓞 F) := ⟨u.asIdeal.under (𝓞 F), Ideal.IsPrime.under _ _, Ideal.under_ne_bot _ u.ne_bot⟩
          have hv : v ∈ T := by obtain ⟨v', hv', _⟩ := (mem_primesAboveFinset_iff F K T u).mp hu; exact (HeightOneSpectrum.ext (Ideal.over_def u.asIdeal v'.asIdeal).symm : v = v') ▸ hv'
          ⟨⟨v, hv⟩, ⟨u.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mpr ⟨u.isPrime, ⟨rfl⟩⟩⟩⟩
        left_inv := fun ⟨⟨v, hv⟩, ⟨Q, hQ⟩⟩ ↦ by
          have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ; have _ := h.1; have _ := h.2
          have hv' : (⟨Q.under (𝓞 F), Ideal.IsPrime.under _ Q, Ideal.under_ne_bot _ (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)⟩ :
            HeightOneSpectrum (𝓞 F)) = v := HeightOneSpectrum.ext (Ideal.over_def Q v.asIdeal).symm
          exact Sigma.ext (Subtype.ext hv') ((Subtype.heq_iff_coe_eq fun Q' ↦ by dsimp only; rw [show Ideal.under (𝓞 F) Q = v.asIdeal from congrArg HeightOneSpectrum.asIdeal hv']).mpr rfl)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (HeightOneSpectrum.ext rfl) }
    rw [← Finset.prod_coe_sort (primesAboveFinset F K T), ← Equiv.prod_comp eT]; simp only [Fintype.prod_sigma]
    calc (∏ x : {v : HeightOneSpectrum (𝓞 F) // v ∈ T}, ∏ c : {Q // Q ∈ IsDedekindDomain.primesOverFinset x.1.asIdeal (𝓞 K)}, _)
        = ∏ x : {v : HeightOneSpectrum (𝓞 F) // v ∈ T}, ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ), _ :=
          Finset.prod_congr rfl fun ⟨v, hv⟩ _ ↦ by
            obtain ⟨hnorm, hloc⟩ := local_euler_tower_eq F K H v ρ
            have hloc_v := hloc (Ideal.absNorm v.asIdeal : ℂ)
            rw [← Finset.prod_coe_sort (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K))] at hloc_v
            refine Eq.trans (Finset.prod_congr rfl fun c _ ↦ ?_) (hloc_v.trans (Finset.prod_congr rfl fun ψ _ ↦ ?_))
            · rw [← New.Tower.alpogeCoeff_asIdeal_eq (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ) (eT ⟨⟨v, hv⟩, c⟩).1]
              rw [show (eT ⟨⟨v, hv⟩, c⟩).1.asIdeal = c.1 from rfl, hnorm c.1 c.2, Nat.cast_pow, mul_comm]
            · rw [← New.Tower.alpogeCoeff_asIdeal_eq (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ) v, mul_comm (Ideal.absNorm v.asIdeal : ℂ)]
      _ = ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ), ∏ x : {v : HeightOneSpectrum (𝓞 F) // v ∈ T}, _ := Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun ψ _ ↦ Finset.prod_coe_sort T (fun v ↦
            (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) * if (galCharToHecke F H ψ).IsUnramifiedAt v then (galCharToHecke F H ψ).localValue v else 0)
  rw [hL0, hT_eq]

/-! ### Subgroup tensor identification and DK Lemmas 5.2 & 5.3 -/

/-- Passing from `O[G]_χ ⊗_{ℤ[G]} M` to `O_χ ⊗_{ℤ[G']} M` preserves cardinality (in fact they are
canonically `O`-linearly isomorphic). -/
theorem card_chiComponent_tensor_eq_subgroup
    {O G : Type} [CommRing O] [CommGroup G] (G' : Subgroup G) (χ : G' →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    letI : Algebra (MonoidAlgebra ℤ G') O :=
      ((χ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G' (algebraMap ℤ O))).toAlgebra
    letI : Module (MonoidAlgebra ℤ G') M :=
      Module.compHom M (MonoidAlgebra.mapDomainRingHom ℤ G'.subtype)
    Nat.card (chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) =
      Nat.card (O ⊗[MonoidAlgebra ℤ G'] M) := by
  let _ : Algebra (MonoidAlgebra ℤ G') O :=
    ((χ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G' (algebraMap ℤ O))).toAlgebra
  let _ : Module (MonoidAlgebra ℤ G') M :=
    Module.compHom M (MonoidAlgebra.mapDomainRingHom ℤ G'.subtype)
  let R := chiComponent O G G' χ
  let N := O ⊗[MonoidAlgebra ℤ G'] M
  let actG : G →* Module.End O N :=
    { toFun := fun g ↦ TensorProduct.AlgebraTensorModule.map LinearMap.id
        ⟨⟨fun m : M ↦ MonoidAlgebra.single g (1 : ℤ) • m, fun _ _ ↦ smul_add _ _ _⟩, fun z m ↦ by
          change MonoidAlgebra.single g (1 : ℤ) • (MonoidAlgebra.mapDomainRingHom ℤ G'.subtype z • m) =
            MonoidAlgebra.mapDomainRingHom ℤ G'.subtype z • (MonoidAlgebra.single g (1 : ℤ) • m)
          rw [← mul_smul, ← mul_smul, mul_comm]⟩
      map_one' := LinearMap.ext fun t ↦ by induction t using TensorProduct.inductionOn with | tmul _ _ => simp [← MonoidAlgebra.one_def] | add _ _ h₁ h₂ => simp [h₁, h₂]
      map_mul' := fun _ _ ↦ LinearMap.ext fun t ↦ by induction t using TensorProduct.inductionOn with
        | tmul _ _ => simp [Module.End.mul_eq_comp, MonoidAlgebra.single_mul_single, ← mul_smul]
        | add _ _ h₁ h₂ => simp [Module.End.mul_eq_comp, h₁, h₂] }
  let actOG : MonoidAlgebra O G →ₐ[O] Module.End O N :=
    MonoidAlgebra.liftNCAlgHom (Algebra.ofId O (Module.End O N)) actG fun o g ↦ LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with | tmul _ _ => simp [actG, Algebra.ofId_apply] | add => simp
  have hactOG : ∀ (g : G) (o o' : O) (m : M),
      actOG (MonoidAlgebra.single g o) (o' ⊗ₜ[ℤ[G']] m) = (o * o') ⊗ₜ[ℤ[G']] (MonoidAlgebra.single g (1 : ℤ) • m) := fun g o o' m ↦ by
    change (MonoidAlgebra.liftNC (Algebra.ofId O (Module.End O N) : O →+* Module.End O N) actG (MonoidAlgebra.single g o)) _ = _
    rw [MonoidAlgebra.liftNC_single]; rfl
  have hker : chiComponentIdeal O G G' χ ≤ RingHom.ker actOG.toRingHom := Ideal.span_le.mpr <| by
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero]
    exact LinearMap.ext fun t ↦ by induction t using TensorProduct.inductionOn with
      | tmul o m =>
        rw [hactOG, hactOG, one_mul, ← MonoidAlgebra.one_def, one_smul,
          show MonoidAlgebra.single (g : G) (1 : ℤ) • m = (MonoidAlgebra.single g (1 : ℤ) : ℤ[G']) • m from by
            change _ = MonoidAlgebra.mapDomainRingHom ℤ G'.subtype (MonoidAlgebra.single g (1 : ℤ)) • m
            rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1; rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
  let mkR : MonoidAlgebra O G →+* R := Ideal.Quotient.mk (chiComponentIdeal O G G' χ)
  let actR : R →+* Module.End O N := Ideal.Quotient.lift _ actOG.toRingHom fun _ h ↦ RingHom.mem_ker.mp (hker h)
  have hactR : ∀ (g : G) (o o' : O) (m : M), actR (mkR (MonoidAlgebra.single g o)) (o' ⊗ₜ[ℤ[G']] m) =
      (o * o') ⊗ₜ[ℤ[G']] (MonoidAlgebra.single g (1 : ℤ) • m) := fun g o o' m ↦ by
    change (Ideal.Quotient.lift _ actOG.toRingHom _ (Ideal.Quotient.mk _ _)) _ = _
    rw [Ideal.Quotient.lift_mk]; exact hactOG g o o' m
  let _ : Module R N :=
    { smul := fun r x ↦ actR r x, one_smul := fun x ↦ by change actR 1 x = x; rw [map_one]; rfl
      mul_smul := fun r s x ↦ by change actR (r * s) x = actR r (actR s x); rw [map_mul]; rfl
      smul_zero := fun r ↦ map_zero (actR r), smul_add := fun r ↦ map_add (actR r)
      add_smul := fun r s x ↦ by change actR (r + s) x = actR r x + actR s x; rw [map_add]; rfl
      zero_smul := fun x ↦ by change actR 0 x = 0; rw [map_zero]; rfl }
  let _ : Module (MonoidAlgebra ℤ G) N := Module.compHom N (algebraMap ℤ[G] R)
  have hact_tmul : ∀ (z : ℤ[G]) (m : M), z • ((1 : O) ⊗ₜ[ℤ[G']] m) = (1 : O) ⊗ₜ[ℤ[G']] (z • m) := fun z m ↦ by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [add_smul, add_smul, TensorProduct.tmul_add, ha, hb]
    | single g a =>
      have h1 : MonoidAlgebra.single g a • ((1 : O) ⊗ₜ[ℤ[G']] m) = (a : O) ⊗ₜ[ℤ[G']] (MonoidAlgebra.single g (1 : ℤ) • m) := by
        change actR (algebraMap ℤ[G] R (MonoidAlgebra.single g a)) ((1 : O) ⊗ₜ[ℤ[G']] m) = _
        rw [IsScalarTower.algebraMap_apply ℤ[G] (MonoidAlgebra O G) R, MonoidAlgebra.algebraMap_def,
          MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq]
        exact (hactR g (a : O) 1 m).trans (by rw [mul_one])
      rw [h1, show MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : ℤ) by simp [MonoidAlgebra.smul_single], smul_assoc]
      have h2 : (a : O) ⊗ₜ[ℤ[G']] (MonoidAlgebra.single g (1 : ℤ) • m) = (1 : O) ⊗ₜ[ℤ[G']] (a • (MonoidAlgebra.single g (1 : ℤ) • m)) := by
        simpa [zsmul_eq_mul] using (map_zsmul ((TensorProduct.mk ℤ[G'] O M).flip (MonoidAlgebra.single g (1 : ℤ) • m)) a (1 : O)).trans
          (map_zsmul (TensorProduct.mk ℤ[G'] O M 1) a (MonoidAlgebra.single g (1 : ℤ) • m)).symm
      exact h2
  let fwd : (R ⊗[ℤ[G]] M) →+ N := (TensorProduct.lift
    { toFun := fun r : R ↦
        { toFun := fun m : M ↦ r • ((1 : O) ⊗ₜ[ℤ[G']] m)
          map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, smul_add]
          map_smul' := fun z m ↦ by
            change r • ((1 : O) ⊗ₜ[ℤ[G']] (z • m)) = (algebraMap ℤ[G] R z) • (r • ((1 : O) ⊗ₜ[ℤ[G']] m))
            rw [← hact_tmul z m]
            change r • ((algebraMap ℤ[G] R z) • ((1 : O) ⊗ₜ[ℤ[G']] m)) = _
            rw [← mul_smul, mul_comm, mul_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _
      map_smul' := fun z r ↦ LinearMap.ext fun m ↦ by
        change ((algebraMap ℤ[G] R z * r) • ((1 : O) ⊗ₜ[ℤ[G']] m)) = (algebraMap ℤ[G] R z) • (r • ((1 : O) ⊗ₜ[ℤ[G']] m))
        rw [mul_smul] }).toAddMonoidHom
  let _ : Module ℤ[G'] (R ⊗[ℤ[G]] M) := Module.compHom _ (MonoidAlgebra.mapDomainRingHom ℤ G'.subtype)
  have hmk_g : ∀ (g : G') (o : O), mkR (MonoidAlgebra.single (g : G) o) = mkR (MonoidAlgebra.single (1 : G) ((χ g : O) * o)) := fun g o ↦ by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have heq : MonoidAlgebra.single (g : G) o - MonoidAlgebra.single (1 : G) ((χ g : O) * o) =
        (MonoidAlgebra.single (g : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ g : O)) * MonoidAlgebra.single (1 : G) o := by
      simp [sub_mul, MonoidAlgebra.single_mul_single]
    exact heq ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨g, rfl⟩)
  let bwd : N →+ (R ⊗[ℤ[G]] M) := (TensorProduct.lift
    { toFun := fun o : O ↦
        { toFun := fun m : M ↦ mkR (MonoidAlgebra.single 1 o) ⊗ₜ[ℤ[G]] m
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun z m ↦ TensorProduct.tmul_smul (MonoidAlgebra.mapDomainRingHom ℤ G'.subtype z) _ m }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [MonoidAlgebra.single_add, TensorProduct.add_tmul]
      map_smul' := fun z o ↦ LinearMap.ext fun m ↦ by
        change mkR (MonoidAlgebra.single 1 (z • o)) ⊗ₜ[ℤ[G]] m =
          MonoidAlgebra.mapDomainRingHom ℤ G'.subtype z • (mkR (MonoidAlgebra.single 1 o) ⊗ₜ[ℤ[G]] m)
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ ha hb => simp only [add_smul, MonoidAlgebra.single_add, map_add, TensorProduct.add_tmul] at ha hb ⊢; rw [ha, hb]
        | single g a =>
          have h1 : MonoidAlgebra.single g a • o = ((a : O) * (χ g : O)) * o := by
            change algebraMap ℤ[G'] O (MonoidAlgebra.single g a) * o = _
            simp [RingHom.algebraMap_toAlgebra, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval]
          have h2 : mkR (MonoidAlgebra.single 1 (((a : O) * (χ g : O)) * o)) =
              algebraMap ℤ[G] R (MonoidAlgebra.single (g : G) a) * mkR (MonoidAlgebra.single 1 o) := by
            rw [IsScalarTower.algebraMap_apply ℤ[G] (MonoidAlgebra O G) R,
              MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq]
            change _ = mkR (MonoidAlgebra.single (g : G) (a : O)) * mkR (MonoidAlgebra.single 1 o)
            rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one,
              show (a : O) * (χ g : O) * o = (χ g : O) * ((a : O) * o) by ring, ← hmk_g, mul_comm (a : O) o]
          rw [h1, h2, ← Algebra.smul_def, ← TensorProduct.smul_tmul']
          change _ = MonoidAlgebra.mapDomainRingHom ℤ G'.subtype (MonoidAlgebra.single g a) • _
          rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl }).toAddMonoidHom
  refine Nat.card_congr ({ toFun := fwd, invFun := bwd, left_inv := fun t ↦ ?_, right_inv := fun t ↦ ?_, map_add' := fwd.map_add } :
      (R ⊗[ℤ[G]] M) ≃+ N).toEquiv
  · induction t using TensorProduct.inductionOn with
    | tmul r m =>
      obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction r₀ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hp hq => simp only [map_add, TensorProduct.add_tmul, hp, hq]
      | single g o =>
        change bwd (actR (mkR (MonoidAlgebra.single g o)) ((1 : O) ⊗ₜ[ℤ[G']] m)) = _
        rw [hactR, mul_one]; change mkR (MonoidAlgebra.single 1 o) ⊗ₜ[ℤ[G]] (MonoidAlgebra.single g (1 : ℤ) • m) = _
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']; congr 1
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ[G] (MonoidAlgebra O G) R,
          MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq, map_one]
        change mkR (MonoidAlgebra.single g (1 : O)) * mkR (MonoidAlgebra.single 1 o) = _
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  · induction t using TensorProduct.inductionOn with
    | tmul o m => change actR (mkR (MonoidAlgebra.single 1 o)) ((1 : O) ⊗ₜ[ℤ[G']] m) = _; rw [hactR, mul_one, ← MonoidAlgebra.one_def, one_smul]
    | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- For a faithful odd character `χ` of `Gal(H / H_p) ≃* G'`, every prime `u ∈ Sram(H / H_p)` is
ramified for `χ`, so `L_{Sram(H/H_p), T_p}(H/H_p, χ, 0) = L_{∅, T_p}(H/H_p, χ, 0)`. -/
theorem smoothedLValueT_baseAscent_ramified_eq_empty
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra K H] [IsAbelianGalois K H]
    (Sram T : Finset (HeightOneSpectrum (𝓞 K))) (hSram : IsRamifiedPrimeSet K H Sram)
    {ρ : (H ≃ₐ[K] H) →* ℂˣ} (hρ_inj : Function.Injective ρ) :
    smoothedLValueT K H Sram T ρ = smoothedLValueT K H ∅ T ρ := by
  classical
  simp only [smoothedLValueT, Finset.prod_empty, mul_one]
  suffices hprod : (∏ v ∈ Sram, ((1 : ℂ) -
      if (galCharToHecke K H ρ).IsUnramifiedAt v then (galCharToHecke K H ρ).localValue v else 0)) = 1 by rw [hprod, mul_one]
  refine Finset.prod_eq_one fun u hu ↦ ?_
  have hram : ∃ Q : Ideal (𝓞 H), ∃ (_ : Q.IsPrime), Q.LiesOver u.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 K) Q := by
    by_contra h; push Not at h; exact (hSram u).mp hu fun Q hQp hQl ↦ @h Q hQp hQl
  obtain ⟨Q, hQp, hQlo, hQram⟩ := hram
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q⟩
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K w.asIdeal w.ne_bot
  have hnot_le : ¬ w.asIdeal.inertia (H ≃ₐ[K] H) ≤ ρ.ker := fun hle ↦ by
    have : u.asIdeal.IsMaximal := u.isMaximal
    have : Finite (𝓞 K ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
    have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 H) u.asIdeal := inferInstance
    have hcard : Nat.card (w.asIdeal.inertia (H ≃ₐ[K] H)) = w.asIdeal.ramificationIdx (𝓞 K) := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn u.asIdeal w.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx u.asIdeal w.asIdeal (H ≃ₐ[K] H)]
    rw [(MonoidHom.ker_eq_bot_iff ρ).mpr hρ_inj, le_bot_iff] at hle
    rw [hle, Nat.card_unique] at hcard
    exact hQram (Ideal.ramificationIdx_eq_one_iff.mp hcard.symm)
  have hc1 := New.Tower.alpogeCoeff_asIdeal_eq (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ) u
  have hc2 := New.Tower.galCharToHecke_coeff_eq ρ u w hσ
  have hco : (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff u.asIdeal =
      (New.Tower.toAlpogeHecke (New.Tower.galCharToHecke K H ρ) (New.Tower.galCharToHecke_isFiniteOrder K H ρ)).coeff u.asIdeal := by congr 1
  rw [← hc1, hco, hc2, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le, sub_zero]

end Lib.BrumerStark.ClassNumber
