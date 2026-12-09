module

public import Lib.BrumerStark.Statement.DyadicTarget
import Lib.BrumerStark.DyadicEq.InertiaNorm
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.RingTheory.PiTensorProduct

/-!
# Character Embedding and Coordinate Projections for `dyadicHiRingOver`

Supporting lemmas for `DyadicRingProps`: the injective evaluation map
`dyadicHiRingOver F H O₀ D.τ ↪ (Ψ_hi → Kbar)` (`exists_inj_dyadicHiRingOver`) and the
`ℤ_[2]`-basis coordinate projections `MonoidAlgebra O₀ G →+ MonoidAlgebra ℤ_[2] G`
(`exists_monoidAlgebra_coordProj`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section DyadicRingPropsHelper

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- `O₀`-algebra isomorphism `minusGroupRing O₀ G c ≃ₐ[O₀] O₀[ℤ/2^{D.gammaExp}]` induced by
`D.galEquivProd` (sending `c ↦ -1`). -/
private noncomputable def minusGroupRingEquivProd (D : DyadicData F H) (O₀ : Type) [CommRing O₀] :
    minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) ≃ₐ[O₀]
      MonoidAlgebra O₀ (Multiplicative (ZMod (2 ^ D.gammaExp))) := by
  let P := Multiplicative (ZMod (2 ^ D.gammaExp))
  letI : NeZero (2 ^ D.gammaExp) := ⟨pow_ne_zero D.gammaExp two_ne_zero⟩
  let gHom : (H ≃ₐ[F] H) →* MonoidAlgebra O₀ P :=
    ((zmodPowHom (-1 : MonoidAlgebra O₀ P) (by norm_num)).coprod
      (MonoidAlgebra.of O₀ P)).comp D.galEquivProd.toMonoidHom
  have hgHom_c : gHom (cmConjAut F H) = -1 := by
    simp only [gHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      D.galEquivProd_cmConjAut, MonoidHom.coprod_apply, map_one, mul_one]
    change (-1 : MonoidAlgebra O₀ P) ^ (1 : ZMod 2).val = -1
    rw [ZMod.val_one, pow_one]
  let toP_raw : MonoidAlgebra O₀ (H ≃ₐ[F] H) →ₐ[O₀] MonoidAlgebra O₀ P :=
    MonoidAlgebra.lift O₀ (MonoidAlgebra O₀ P) (H ≃ₐ[F] H) gHom
  let toP : minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) →ₐ[O₀] MonoidAlgebra O₀ P :=
    Ideal.Quotient.liftₐ _ toP_raw fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, map_add, show toP_raw (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : O₀)) +
        toP_raw (MonoidAlgebra.single (cmConjAut F H) (1 : O₀)) = 0 by simp [toP_raw, hgHom_c],
        zero_mul]
  let fromP : MonoidAlgebra O₀ P →ₐ[O₀] minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) :=
    MonoidAlgebra.lift O₀ _ P
      (((Ideal.Quotient.mk _).toMonoidHom.comp (MonoidAlgebra.of O₀ (H ≃ₐ[F] H))).comp
        (D.galEquivProd.symm.toMonoidHom.comp (MonoidHom.inr _ P)))
  refine AlgEquiv.ofAlgHom toP fromP ?_ ?_
  · apply MonoidAlgebra.algHom_ext
    · intro p
      have hp : fromP (MonoidAlgebra.single p 1) =
          Ideal.Quotient.mk _ (MonoidAlgebra.single (D.galEquivProd.symm (1, p)) (1 : O₀)) := by
        simp [fromP]
      rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, hp]
      change toP_raw (MonoidAlgebra.single (D.galEquivProd.symm (1, p)) (1 : O₀)) = _
      simp [toP_raw, gHom]
    · ext
  · refine AlgHom.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    suffices h : (fromP.comp toP).comp (Ideal.Quotient.mkₐ O₀ _) = Ideal.Quotient.mkₐ O₀ _ from
      DFunLike.congr_fun h z
    apply MonoidAlgebra.algHom_ext
    · intro σ
      obtain ⟨ε, k, rfl⟩ := D.hγ σ
      let cO : MonoidAlgebra O₀ (H ≃ₐ[F] H) :=
        MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : O₀) + MonoidAlgebra.single (cmConjAut F H) 1
      have hc : Ideal.Quotient.mk (Ideal.span {cO}) (MonoidAlgebra.single (cmConjAut F H) (1 : O₀)) =
          -1 := symm <| neg_eq_iff_add_eq_zero.mpr <| Ideal.Quotient.eq_zero_iff_mem.mpr <|
        Ideal.subset_span rfl
      have hγ_res : fromP (toP (Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : O₀)))) =
          Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : O₀)) := by
        change fromP (toP_raw (MonoidAlgebra.single D.γ (1 : O₀))) = _
        simp only [toP_raw, MonoidAlgebra.lift_single, one_smul, gHom, MonoidHom.comp_apply,
          MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, D.galEquivProd_gamma,
          MonoidHom.coprod_apply, map_one, one_mul, fromP, MonoidHom.inr_apply,
          MonoidAlgebra.of_apply]
        rw [← D.galEquivProd_gamma, D.galEquivProd.symm_apply_apply]; rfl
      have hc_res : fromP (toP (Ideal.Quotient.mk _ (MonoidAlgebra.single (cmConjAut F H) (1 : O₀)))) =
          Ideal.Quotient.mk _ (MonoidAlgebra.single (cmConjAut F H) (1 : O₀)) := by
        change fromP (toP_raw (MonoidAlgebra.single (cmConjAut F H) (1 : O₀))) = _
        simp only [toP_raw, MonoidAlgebra.lift_single, one_smul, hgHom_c, map_neg, map_one]
        exact hc.symm
      have hsr : MonoidAlgebra.single ((if ε then cmConjAut F H else 1) * D.γ ^ k) (1 : O₀) =
          (if ε then MonoidAlgebra.single (cmConjAut F H) (1 : O₀) else 1) *
            (MonoidAlgebra.single D.γ (1 : O₀)) ^ k := by
        cases ε <;> simp [MonoidAlgebra.single_pow, MonoidAlgebra.one_def]
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hsr, map_mul,
        map_pow]
      cases ε <;> simp [hγ_res, hc_res]
    · ext

/-- Injective ring homomorphism from `dyadicHiRingOver F H O₀ D.τ` into a product of copies
of `Kbar := AlgebraicClosure (FractionRing O₀)` compatible with `O₀`-scalars: joint evaluation
at the characters `ψ` of `ℤ/2^{D.gammaExp}` with `ψ(τ) ≠ 1`. -/
theorem exists_inj_dyadicHiRingOver (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    ∃ (I : Type) (f : dyadicHiRingOver F H O₀ D.τ →+* (I → AlgebraicClosure (FractionRing O₀))),
      Function.Injective f ∧
        ∀ (c : O₀) (i : I), f (algebraMap O₀ _ c) i =
          algebraMap (FractionRing O₀) (AlgebraicClosure (FractionRing O₀)) (algebraMap O₀ _ c) := by
  let K := FractionRing O₀
  let Kbar := AlgebraicClosure K
  let ι₀ : O₀ →+* Kbar := (algebraMap K Kbar).comp (algebraMap O₀ K)
  have hι₀ : Function.Injective ι₀ :=
    (algebraMap K Kbar).injective.comp (IsFractionRing.injective O₀ K)
  have hinjO : Function.Injective (algebraMap ℤ_[2] O₀) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have : CharZero O₀ := ⟨fun m n h ↦ CharZero.cast_injective <| hinjO <| by simpa using h⟩
  have : CharZero Kbar := ⟨fun m n h ↦ CharZero.cast_injective <| hι₀ <| by simpa using h⟩
  let P := Multiplicative (ZMod (2 ^ D.gammaExp))
  let e := minusGroupRingEquivProd D O₀
  let pτ : P := (D.galEquivProd D.τ).2
  have hτ_fst : (D.galEquivProd D.τ).1 = 1 := by
    change (D.galEquivProd (D.γ ^ D.n)).1 = 1
    rw [map_pow, D.galEquivProd_gamma]; simp
  have heτ : e (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) =
      MonoidAlgebra.single pτ (1 : O₀) - 1 := by
    have halg : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single D.τ (1 : ℤ) - 1) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single D.τ (1 : O₀) - 1) := by
      rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (MonoidAlgebra O₀ (H ≃ₐ[F] H)) (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H))]
      simp [MonoidAlgebra.algebraMap_def, Ideal.Quotient.algebraMap_eq]
    rw [halg, map_sub (Ideal.Quotient.mk _), map_one (Ideal.Quotient.mk _), map_sub e, map_one e]
    congr 1
    dsimp only [e, minusGroupRingEquivProd]
    change MonoidAlgebra.lift O₀ (MonoidAlgebra O₀ P) (H ≃ₐ[F] H) _
      (MonoidAlgebra.single D.τ (1 : O₀)) = _
    simp [pτ, hτ_fst]
  let := Fintype.ofFinite P
  have hne0 : Monoid.exponent P ≠ 0 := fun h0 ↦ Fintype.card_ne_zero
    (zero_dvd_iff.mp (h0 ▸ Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one))
  have : NeZero ((Monoid.exponent P : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.mpr hne0⟩
  have : HasEnoughRootsOfUnity Kbar (Monoid.exponent P) := inferInstance
  let j : MonoidAlgebra O₀ P →+* MonoidAlgebra Kbar P := MonoidAlgebra.mapRingHom P ι₀
  have hj : Function.Injective j := fun a b hab ↦ by
    ext p; apply hι₀; simpa [j] using congrArg (fun z : MonoidAlgebra Kbar P ↦ z.coeff p) hab
  let evalP : MonoidAlgebra O₀ P →+* ((P →* Kbarˣ) → Kbar) :=
    RingHom.pi fun ψ ↦ (ψ.charEval : MonoidAlgebra Kbar P →+* Kbar).comp j
  have hevalP_inj : Function.Injective evalP := fun a b hab ↦ hj <| Set.jointEval_injective <| by
    ext ⟨ψ, _⟩; rw [Set.jointEval_apply, Set.jointEval_apply]; exact congrFun hab ψ
  let Ψ_hi := { ψ : P →* Kbarˣ // (ψ pτ : Kbar) ≠ 1 }
  let evHi_minus : minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) →+* (Ψ_hi → Kbar) :=
    (RingHom.pi fun ψ : Ψ_hi ↦ (ψ.1.charEval : MonoidAlgebra Kbar P →+* Kbar).comp j).comp e.toRingHom
  have hker_iff : ∀ x, evHi_minus x = 0 ↔ x ∈ annihilatorIdeal
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) := by
    intro x
    simp only [annihilatorIdeal, LinearMap.mem_ker, LinearMap.mulLeft_apply]
    have hτx : (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) * x = 0 ↔
        ∀ ψ : P →* Kbarˣ, ((ψ pτ : Kbar) - 1) * evalP (e x) ψ = 0 := by
      rw [← e.injective.eq_iff, map_mul, map_zero, heτ, ← hevalP_inj.eq_iff, map_mul, map_zero,
        funext_iff]
      refine forall_congr' fun ψ ↦ ?_
      have h1 : evalP (MonoidAlgebra.single pτ (1 : O₀) - 1) ψ = (ψ pτ : Kbar) - 1 := by
        simp [evalP, j, MonoidAlgebra.mapRingHom_single, TauCeti.DiagonalizableGroup.point_single]
      rw [Pi.mul_apply, Pi.zero_apply, h1]
    rw [hτx]
    classical
    refine ⟨fun h ψ ↦ if hψ : (ψ pτ : Kbar) = 1 then by simp [hψ] else by
      have h2 : evalP (e x) ψ = 0 := congrFun h ⟨ψ, hψ⟩
      rw [h2, mul_zero], fun h ↦ funext fun ⟨ψ, hψ⟩ ↦
      (mul_eq_zero.mp (h ψ)).resolve_left (sub_ne_zero.mpr hψ)⟩
  let hiEmbed : dyadicHiRingOver F H O₀ D.τ →+* (Ψ_hi → Kbar) :=
    Ideal.Quotient.lift _ evHi_minus fun x hx ↦ (hker_iff x).mpr hx
  refine ⟨Ψ_hi, hiEmbed, fun a b hab ↦ ?_, fun c ⟨ψ, _⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a - b)
    have hsub : hiEmbed (Ideal.Quotient.mk _ x) = 0 := by
      rw [hx, RingHom.map_sub, hab, sub_self]
    rw [← sub_eq_zero, ← hx, Ideal.Quotient.eq_zero_iff_mem]
    exact (hker_iff x).mp hsub
  · change hiEmbed (Ideal.Quotient.mk _ (algebraMap O₀ _ c)) ⟨ψ, _⟩ = ι₀ c
    rw [Ideal.Quotient.lift_mk]
    change ψ.charEval (MonoidAlgebra.mapRingHom P ι₀ (e (algebraMap O₀ _ c))) = ι₀ c
    rw [e.commutes]
    change ψ.charEval (MonoidAlgebra.mapRingHom P ι₀ (MonoidAlgebra.single (1 : P) c)) = ι₀ c
    rw [MonoidAlgebra.mapRingHom_single]; simp [TauCeti.DiagonalizableGroup.point_single]

/-- Coordinate projections `πM i : MonoidAlgebra O₀ G →+ MonoidAlgebra ℤ_[2] G` along a
`ℤ_[2]`-basis `b` of `O₀`: they are `MonoidAlgebra ℤ_[2] G`-semilinear and reconstruct the
identity as `x = ∑ i, b i • πM i x`. -/
theorem exists_monoidAlgebra_coordProj {O₀ G : Type} [CommRing O₀] [Algebra ℤ_[2] O₀] [Group G]
    {n : ℕ} (b : Module.Basis (Fin n) ℤ_[2] O₀) :
    ∃ πM : Fin n → MonoidAlgebra O₀ G →+ MonoidAlgebra ℤ_[2] G,
      (∀ (i : Fin n) (g : G) (a : O₀),
        πM i (MonoidAlgebra.single g a) = MonoidAlgebra.single g (b.coord i a)) ∧
      (∀ (i : Fin n) (r : MonoidAlgebra ℤ_[2] G) (x : MonoidAlgebra O₀ G),
        πM i (MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] O₀) r * x) = r * πM i x) ∧
      ∀ x : MonoidAlgebra O₀ G,
        (∑ i : Fin n, b i • MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] O₀) (πM i x)) = x := by
  let ιG : MonoidAlgebra ℤ_[2] G →+* MonoidAlgebra O₀ G :=
    MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] O₀)
  let πM (i : Fin n) : MonoidAlgebra O₀ G →+ MonoidAlgebra ℤ_[2] G :=
    { toFun := fun x ↦ MonoidAlgebra.ofCoeff (x.coeff.mapRange (b.coord i) (map_zero _))
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [Finsupp.mapRange_add] }
  have hπM_single : ∀ (i : Fin n) (g : G) (a : O₀),
      πM i (MonoidAlgebra.single g a) = MonoidAlgebra.single g (b.coord i a) := fun i g a ↦ by
    ext h; simp [πM, Finsupp.mapRange_single]
  have hπM_mul : ∀ (i : Fin n) (r : MonoidAlgebra ℤ_[2] G) (x : MonoidAlgebra O₀ G),
      πM i (ιG r * x) = r * πM i x := by
    intro i r x
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ => simp only [map_add, add_mul, hr₁, hr₂]
    | single g a =>
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => simp only [mul_add, map_add, hx₁, hx₂]
      | single h c =>
        simp only [ιG, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single, hπM_single]
        congr 1
        rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hπM_sum : ∀ x : MonoidAlgebra O₀ G,
      (∑ i : Fin n, b i • ιG (πM i x)) = x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, smul_add, Finset.sum_add_distrib, hx₁, hx₂]
    | single g c =>
      have hterm : ∀ i : Fin n,
          b i • ιG (πM i (MonoidAlgebra.single g c)) =
            MonoidAlgebra.singleAddHom g ((b.coord i c) • b i) := fun i ↦ by
        simp only [hπM_single, ιG, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.smul_single,
          MonoidAlgebra.singleAddHom_apply, smul_eq_mul]
        rw [mul_comm (b i), ← Algebra.smul_def]
      simp_rw [hterm, b.coord_apply]
      rw [← map_sum, b.sum_repr c]
      rfl
  exact ⟨πM, hπM_single, hπM_mul, hπM_sum⟩

end DyadicRingPropsHelper

end Lib.BrumerStark
