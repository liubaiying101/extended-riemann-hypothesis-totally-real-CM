module

public import Lib.BrumerStark.DyadicRibet.Cor72Algebra
public import Lib.BrumerStark.DyadicRibet.Cor72CocycleDescentHelper1
import Lib.BrumerStark.Core.FittingBridge
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Helper part 4 for `Cor72CocycleDescent`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72CocycleDescentHelper

section DescentTheorems

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- Fitting inclusion over `R_hi(E.O₀)` from `Drib.fitting_le` and `R ⊗ ∇ ↠ M` (`BS2` L532). -/
theorem fitting_nabla_over_O₀_le_of_equiv (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀)
    (M : Type) [AddCommGroup M] [Module (dyadicHiRingOver F H E.O₀ D.τ) M]
    (e : NBar E Drib ≃+ M)
    (he_smul : ∀ (r : dyadicHiRingOver F H E.O₀ D.τ) (x : NBar E Drib),
      r • e x = e ((algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
        (dyadicHiRingInvolution F H E.O₀ D.τ r)) • x))
    (f : dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla →ₗ[
        dyadicHiRingOver F H E.O₀ D.τ] M)
    (hf : Function.Surjective f) :
    ∀ y : dyadicHiRingOver F H E.O₀ D.τ,
      MemFittingIdealZero (dyadicHiRingOver F H E.O₀ D.τ)
        (dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) y →
      dyadicHiRingInvolution F H E.O₀ D.τ y ∈ Ideal.span {E.x} := by
  let _ := ‹Algebra F New.Ω›; let _ := ‹Algebra H New.Ω›; let _ := ‹IsScalarTower F H New.Ω›
  intro y hy
  have hy_sharp : MemFittingIdealZero (dyadicHiRingOver F H E.O₀ D.τ) M y :=
    memFittingIdealZero_of_surjective hf hy
  let R := dyadicHiRingOver F H E.O₀ D.τ
  let σ := dyadicHiRingInvolution F H E.O₀ D.τ
  let _ : Module R (NBar E Drib) := Module.compHom (NBar E Drib) (algebraMap R E.Hecke)
  have he_symm_smul : ∀ (r : R) (m : M), e.symm (σ r • m) = r • e.symm m := fun r m ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    conv_lhs => rw [← e.apply_symm_apply m]
    rw [he_smul, dyadicHiRingInvolution_symm_eq_self]
    rfl
  have hy_untwist : MemFittingIdealZero R (NBar E Drib) (σ y) := by
    obtain ⟨n, g, hg_surj, hg_mem⟩ := hy_sharp
    let g' : (Fin n → R) →ₗ[R] NBar E Drib :=
      { toFun := fun v ↦ e.symm (g (fun i ↦ σ (v i)))
        map_add' := fun v w ↦ by
          have hvw : (fun i ↦ σ ((v + w) i)) = (fun i ↦ σ (v i)) + (fun i ↦ σ (w i)) :=
            funext fun i ↦ map_add σ (v i) (w i)
          rw [hvw, g.map_add, map_add]
        map_smul' := fun r v ↦ by
          change e.symm (g (fun i ↦ σ (r * v i))) = r • e.symm (g (fun i ↦ σ (v i)))
          rw [show (fun i ↦ σ (r * v i)) = σ r • (fun i ↦ σ (v i)) from
            funext fun i ↦ map_mul σ r (v i), g.map_smul, he_symm_smul] }
    refine ⟨n, g', fun m ↦ ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hg_surj (e m)
      refine ⟨fun i ↦ σ (v i), ?_⟩
      change e.symm (g (fun i ↦ σ (σ (v i)))) = m
      rw [show (fun i ↦ σ (σ (v i))) = v from funext fun i ↦
        dyadicHiRingInvolution_symm_eq_self F H E.O₀ D.τ (v i), hv, e.symm_apply_apply]
    · have him : ∀ z ∈ Ideal.span {d : R | ∃ A : Fin n → Fin n → R,
          (∀ i, A i ∈ LinearMap.ker g) ∧ (Matrix.of A).det = d},
          σ z ∈ Ideal.span {d : R | ∃ A : Fin n → Fin n → R,
            (∀ i, A i ∈ LinearMap.ker g') ∧ (Matrix.of A).det = d} := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem _ hA =>
          obtain ⟨A, hA_ker, rfl⟩ := hA
          refine Ideal.subset_span ⟨fun i j ↦ σ (A i j), fun i ↦ ?_, ?_⟩
          · rw [LinearMap.mem_ker]
            change e.symm (g (fun j ↦ σ (σ (A i j)))) = 0
            rw [show (fun j ↦ σ (σ (A i j))) = A i from funext fun j ↦
              dyadicHiRingInvolution_symm_eq_self F H E.O₀ D.τ (A i j),
              LinearMap.mem_ker.mp (hA_ker i), map_zero]
          · exact (RingHom.map_det σ.toRingHom (Matrix.of A)).symm
        | zero => simp [zero_mem]
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
        | smul r _ _ ih => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ih
      exact him y hg_mem
  let Q := R ⧸ Ideal.span {E.x}
  let _ : Module R Drib.N := Module.compHom Drib.N (algebraMap R E.Hecke)
  have _ : IsScalarTower R E.Hecke Drib.N := ⟨fun r t n ↦ by
    rw [Algebra.smul_def]
    change (algebraMap R E.Hecke r * t) • n = algebraMap R E.Hecke r • (t • n)
    rw [mul_smul]⟩
  have _ := Drib.finite
  have _ := E.finite
  have _ : Module.Finite R Drib.N := Module.Finite.trans E.Hecke Drib.N
  have _ : Module.Finite R (NBar E Drib) :=
    Module.Finite.of_surjective ((dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Drib.N)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _)
  have hy_Q : MemFittingIdealZero Q (Q ⊗[R] NBar E Drib) (algebraMap R Q (σ y)) :=
    memFittingIdealZero_baseChange hy_untwist
  let _ : Algebra E.Hecke Q := E.φ.toRingHom.toAlgebra
  have hker_surj : ∀ q : Q, E.φ (Function.surjInv E.φ_surjective q) = q :=
    Function.surjInv_eq E.φ_surjective
  let qsmul : Q → NBar E Drib → NBar E Drib := fun q m ↦ (Function.surjInv E.φ_surjective q) • m
  have hqsmul_sub : ∀ (a b : E.Hecke) (n : Drib.N), E.φ a = E.φ b →
      (Submodule.Quotient.mk (a • n) : NBar E Drib) = Submodule.Quotient.mk (b • n) :=
    fun a b n hab ↦ mk_smul_eq_of_sub_mem E
      (RingHom.mem_ker.mpr ((E.φ.map_sub a b).trans (sub_eq_zero.mpr hab))) n
  have hqsmul_mk : ∀ (q : Q) (n : Drib.N),
      (Function.surjInv E.φ_surjective q) • (Submodule.Quotient.mk n : NBar E Drib) =
        Submodule.Quotient.mk ((Function.surjInv E.φ_surjective q) • n) := by
    intro q n; rw [Submodule.Quotient.mk_smul]
  let _ : Module Q (NBar E Drib) :=
    { smul := qsmul
      one_smul := fun m ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        refine (hqsmul_mk 1 n).trans ((hqsmul_sub _ 1 n ((hker_surj 1).trans (map_one E.φ).symm)).trans
          (congrArg Submodule.Quotient.mk (one_smul E.Hecke n)))
      mul_smul := fun q₁ q₂ m ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        refine (hqsmul_mk (q₁ * q₂) n).trans ((hqsmul_sub _
          (Function.surjInv E.φ_surjective q₁ * Function.surjInv E.φ_surjective q₂) n
          (by simp only [map_mul, hker_surj])).trans ?_)
        rw [mul_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]; rfl
      smul_zero := fun q ↦ smul_zero (Function.surjInv E.φ_surjective q)
      smul_add := fun q a b ↦ smul_add (Function.surjInv E.φ_surjective q) a b
      add_smul := fun q₁ q₂ m ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        refine (hqsmul_mk (q₁ + q₂) n).trans ((hqsmul_sub _
          (Function.surjInv E.φ_surjective q₁ + Function.surjInv E.φ_surjective q₂) n
          (by simp only [map_add, hker_surj])).trans ?_)
        rw [add_smul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_smul]; rfl
      zero_smul := fun m ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        refine (hqsmul_mk 0 n).trans ((hqsmul_sub _ 0 n ((hker_surj 0).trans (map_zero E.φ).symm)).trans ?_)
        rw [zero_smul, Submodule.Quotient.mk_zero] }
  have _ : IsScalarTower R Q (NBar E Drib) := ⟨fun r q m ↦ by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [Algebra.smul_def]
    refine (hqsmul_mk (algebraMap R Q r * q) n).trans ((hqsmul_sub _
      (algebraMap R E.Hecke r * Function.surjInv E.φ_surjective q) n
      ((hker_surj _).trans ((congrArg₂ (· * ·) (E.φ.commutes r) (hker_surj q)).symm.trans
        (E.φ.map_mul _ _).symm))).trans ?_)
    rw [mul_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]; rfl⟩
  have hQ_to_bar : Function.Surjective (LinearMap.liftBaseChange Q (LinearMap.id : NBar E Drib →ₗ[R] NBar E Drib)) :=
    fun m ↦ ⟨1 ⊗ₜ m, by simp⟩
  have hy_barQ : MemFittingIdealZero Q (NBar E Drib) (algebraMap R Q (σ y)) :=
    memFittingIdealZero_of_surjective hQ_to_bar hy_Q
  let bar_to_QN : NBar E Drib →ₗ[Q] Q ⊗[E.Hecke] Drib.N :=
    { toFun := Submodule.liftQ _ ((TensorProduct.mk E.Hecke Q Drib.N) 1) (fun n hn ↦ by
        refine Submodule.smul_induction_on hn
          (fun r hr z _ ↦ by
            change (1 : Q) ⊗ₜ[E.Hecke] (r • z) = 0
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
            change E.φ.toRingHom r ⊗ₜ[E.Hecke] z = 0
            rw [RingHom.mem_ker.mp hr, TensorProduct.zero_tmul])
          (fun _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2))
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun q m ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        change (1 : Q) ⊗ₜ[E.Hecke] (Function.surjInv E.φ_surjective q • n) =
          q • ((1 : Q) ⊗ₜ[E.Hecke] n)
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        change E.φ (Function.surjInv E.φ_surjective q) ⊗ₜ[E.Hecke] n = _
        rw [Function.surjInv_eq E.φ_surjective, TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  have hbar_surj : Function.Surjective bar_to_QN := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q n =>
      obtain ⟨t, rfl⟩ := E.φ_surjective q
      refine ⟨Submodule.Quotient.mk (t • n), ?_⟩
      change (1 : Q) ⊗ₜ[E.Hecke] (t • n) = E.φ t ⊗ₜ[E.Hecke] n
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
    | add _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  have hy_QN : MemFittingIdealZero Q (Q ⊗[E.Hecke] Drib.N) (algebraMap R Q (σ y)) :=
    memFittingIdealZero_of_surjective hbar_surj hy_barQ
  have _ : Module.Finite Q (Q ⊗[E.Hecke] Drib.N) := inferInstance
  have hfit := mem_fittingIdeal_of_memFittingIdealZero hy_QN
  rw [TauCeti.fittingIdeal_baseChange] at hfit
  have hle : TauCeti.fittingIdeal E.Hecke Drib.N 0 ≤ dyadicEisensteinIdeal E := fun x hx ↦
    Drib.fitting_le x (memFittingIdealZero_of_mem_fittingIdeal hx)
  have hbot : Ideal.map (algebraMap E.Hecke Q) (TauCeti.fittingIdeal E.Hecke Drib.N 0) = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (RingHom.mem_ker (f := E.φ.toRingHom)).mp (hle hx)
  rw [hbot, Ideal.mem_bot] at hfit
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hfit

end DescentTheorems

end Cor72CocycleDescentHelper

end Lib.BrumerStark.DyadicRibet
