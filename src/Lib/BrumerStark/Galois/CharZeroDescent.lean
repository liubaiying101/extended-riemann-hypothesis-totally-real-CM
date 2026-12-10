module

public import Lib.BrumerStark.Galois.DVRClosure
public import Lib.BrumerStark.Interface.DyadicCongruenceDatum
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Triangular Orientation Swap and Product Gluing for `DyadicGaloisPillar`

Provides:
* `swapGL` and `isOrdinaryTriangularAt_of_isOrdinaryBasisAt`: converts upper-triangular
  `IsOrdinaryBasisAt` (`[[*, *], [0, η]]`) into lower-triangular `IsOrdinaryTriangularAt`
  (`[[η, 0], [*, *]]`).
* `piGL` and `mapGL`: product and ring-hom functoriality on `GL (Fin 2)`.
* `assembleDyadicGaloisRepDatum`: glues factor representations `ρ_i : Gal(New.Ω/F) →* GL₂(O_i)`
  over finite `ℤ_[2]`-DVRs `O_i` (`IsFractionRing O_i (K i)`) along a splitting
  `e : FractionRing E.Hecke ≃ₐ[E.O₀] ∀ i, K i` into a complete `DyadicGaloisRepDatum E` with FG
  `E.Hecke`-lattice `∏ M₂(O_i)` and `2^n`-adic continuity.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-! ### Functoriality of `GL (Fin 2)` and triangular swap -/

/-- Ring-hom functoriality `GL (Fin 2) R →* GL (Fin 2) S`. -/
def mapGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GL (Fin 2) R →* GL (Fin 2) S :=
  Matrix.GeneralLinearGroup.map f

@[simp]
lemma mapGL_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL (Fin 2) R) (a b : Fin 2) :
    ((mapGL f g : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) a b =
      f ((g : Matrix (Fin 2) (Fin 2) R) a b) := rfl

/-- The coordinate-swap matrix `[[0, 1], [1, 0]] ∈ GL (Fin 2) K`. -/
def swapGL (K : Type*) [CommRing K] : GL (Fin 2) K where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

lemma swapGL_inv (K : Type*) [CommRing K] : (swapGL K)⁻¹ = swapGL K := rfl

lemma conj_swapGL_apply {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    (((swapGL K)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X *
        (swapGL K : Matrix (Fin 2) (Fin 2) K) = !![X 1 1, X 1 0; X 0 1, X 0 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapGL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Converts upper-triangular `IsOrdinaryBasisAt` (`#5`) to lower-triangular
`IsOrdinaryTriangularAt` (`#5₂`) via right multiplication by `swapGL`. -/
theorem isOrdinaryTriangularAt_of_isOrdinaryBasisAt {F O' : Type} [Field F] [NumberField F]
    [Algebra F New.Ω] [CommRing O'] [IsDomain O']
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} {A : ValuationSubring New.Ω} {q : ℕ} {u : O'}
    {M : GL (Fin 2) (FractionRing O')} (hM : IsOrdinaryBasisAt ρ A q u M) :
    IsOrdinaryTriangularAt ((mapGL (algebraMap O' (FractionRing O'))).comp ρ) A q
      (algebraMap O' (FractionRing O') u) (M * swapGL (FractionRing O')) := by
  intro g hg
  have hbase := hM g hg
  have hconj : ((((M * swapGL (FractionRing O'))⁻¹ *
        ((mapGL (algebraMap O' (FractionRing O'))).comp ρ) g *
        (M * swapGL (FractionRing O')) : GL (Fin 2) (FractionRing O')) :
      Matrix (Fin 2) (Fin 2) (FractionRing O'))) =
      !![conjByGL M (repMatrixK ρ g) 1 1, conjByGL M (repMatrixK ρ g) 1 0;
         conjByGL M (repMatrixK ρ g) 0 1, conjByGL M (repMatrixK ρ g) 0 0] := by
    rw [← conj_swapGL_apply (conjByGL M (repMatrixK ρ g))]
    simp only [conjByGL, repMatrixK, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc,
      MonoidHom.comp_apply]
    rfl
  rw [hconj]
  exact ⟨hbase.1, fun hi ↦ hbase.2.1 hi, fun hf ↦ hbase.2.2 hf⟩

/-- Product isomorphism `(∀ i, GL (Fin 2) (K i)) ≃* GL (Fin 2) (∀ i, K i)`. -/
def piGL {ι : Type*} {K : ι → Type*} [∀ i, CommRing (K i)] :
    (∀ i, GL (Fin 2) (K i)) ≃* GL (Fin 2) (∀ i, K i) where
  toFun f :=
    { val := Matrix.of fun a b i ↦ (f i : Matrix (Fin 2) (Fin 2) (K i)) a b
      inv := Matrix.of fun a b i ↦ ((f i)⁻¹ : Matrix (Fin 2) (Fin 2) (K i)) a b
      val_inv := by
        ext a b i
        have h : (∑ c : Fin 2, (f i : Matrix (Fin 2) (Fin 2) (K i)) a c *
            ((f i)⁻¹ : Matrix (Fin 2) (Fin 2) (K i)) c b) = (1 : Matrix (Fin 2) (Fin 2) (K i)) a b := by
          simpa [Matrix.mul_apply] using congrFun (congrFun (f i).val_inv a) b
        by_cases hab : a = b <;> simpa [Matrix.mul_apply, Matrix.one_apply, hab] using h
      inv_val := by
        ext a b i
        have h : (∑ c : Fin 2, ((f i)⁻¹ : Matrix (Fin 2) (Fin 2) (K i)) a c *
            (f i : Matrix (Fin 2) (Fin 2) (K i)) c b) = (1 : Matrix (Fin 2) (Fin 2) (K i)) a b := by
          simpa [Matrix.mul_apply] using congrFun (congrFun (f i).inv_val a) b
        by_cases hab : a = b <;> simpa [Matrix.mul_apply, Matrix.one_apply, hab] using h }
  invFun M i := mapGL (Pi.evalRingHom K i) M
  left_inv f := funext fun i ↦ Units.ext <| Matrix.ext fun a b ↦ rfl
  right_inv M := Units.ext <| Matrix.ext fun a b ↦ funext fun i ↦ rfl
  map_mul' f g := by
    apply Units.ext; ext a b i
    simp [Matrix.mul_apply, Units.val_mul]

/-! ### Dyadic Galois representation gluing from minimal-prime factors -/

section DyadicGlue

lemma exists_maxIdeal_pow_le_span_two_pow {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[2] O'] [Module.Finite ℤ_[2] O'] (n : ℕ) :
    ∃ M : ℕ, IsLocalRing.maximalIdeal O' ^ M ≤ Ideal.span {(2 : O') ^ n} := by
  have : CharZero O' := charZero_of_finite_padicInt_dvr 2 O'
  have h2 : (2 : O') ≠ 0 := by norm_num
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  obtain ⟨e, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h2 hϖ
  exact ⟨e * n, by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, he, mul_pow,
      ← Units.val_pow_eq_pow_val, ← pow_mul, Ideal.span_singleton_mul_left_unit (Units.isUnit _)]⟩

/-- Glues a finite family of `2`-ordinary irreducible Galois representations
`ρ_i : Gal(New.Ω/F) →* GL (Fin 2) (O_i)` into a `DyadicGaloisRepDatum E` along an algebra
isomorphism `e : FractionRing E.Hecke ≃ₐ[E.O₀] ∀ i, K i` with `IsFractionRing (O_i) (K i)`. -/
def assembleDyadicGaloisRepDatum {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] {D : DyadicData F H}
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)} (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω]
    {ι : Type} [Fintype ι]
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra E.O₀ (K i)]
    (O_i : ι → Type) [∀ i, CommRing (O_i i)] [∀ i, IsDomain (O_i i)]
    [∀ i, IsDiscreteValuationRing (O_i i)] [∀ i, Algebra ℤ_[2] (O_i i)]
    [∀ i, Module.Finite ℤ_[2] (O_i i)] [∀ i, Algebra E.O₀ (O_i i)]
    [∀ i, Module.Finite E.O₀ (O_i i)] [∀ i, Algebra (O_i i) (K i)]
    [∀ i, IsScalarTower E.O₀ (O_i i) (K i)] [∀ i, IsFractionRing (O_i i) (K i)]
    (e : FractionRing E.Hecke ≃ₐ[E.O₀] ∀ i, K i)
    (eig_i : ∀ i, E.Hecke →ₐ[E.O₀] O_i i)
    (heig_compat : ∀ (i : ι) (t : E.Hecke),
      e (algebraMap E.Hecke (FractionRing E.Hecke) t) i = algebraMap (O_i i) (K i) (eig_i i t))
    (ρ_i : ∀ i, Gal(New.Ω/F) →* GL (Fin 2) (O_i i))
    (hcont : ∀ i, IsAdicContinuousRep (ρ_i i))
    (hunr : ∀ i, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ_i i g = 1)
    (htrace : ∀ i, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          Matrix.trace (ρ_i i σ : Matrix (Fin 2) (Fin 2) (O_i i)) = eig_i i (E.T v))
    (hdet : ∀ i, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (ρ_i i σ : Matrix (Fin 2) (Fin 2) (O_i i)).det =
            eig_i i (algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
                (diamondChar F H (dyadicHiRingOver F H E.O₀ D.τ) v) *
              (Ideal.absNorm v.asIdeal : E.Hecke) ^ (E.k - 1)))
    (hirr : ∀ i, ∀ v : Fin 2 → K i, v ≠ 0 →
      ∃ g : Gal(New.Ω/F), ∀ a : K i,
        ((ρ_i i g : Matrix (Fin 2) (Fin 2) (O_i i)).map (algebraMap (O_i i) (K i))) *ᵥ v ≠ a • v)
    (hord : ∀ i, ∀ v ∈ D.S, ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
      ∃ M : GL (Fin 2) (K i),
        IsOrdinaryTriangularAt ((mapGL (algebraMap (O_i i) (K i))).comp (ρ_i i)) A
          (Ideal.absNorm v.asIdeal) (algebraMap (O_i i) (K i) (eig_i i (E.U v))) M) :
    DyadicGaloisRepDatum E := by
  classical
  let eGL : GL (Fin 2) (∀ i, K i) →* GL (Fin 2) (FractionRing E.Hecke) :=
    mapGL e.symm.toRingHom
  let ρPi : Gal(New.Ω/F) →* GL (Fin 2) (∀ i, K i) :=
    { toFun := fun g ↦ piGL fun i ↦ mapGL (algebraMap (O_i i) (K i)) (ρ_i i g)
      map_one' := by simp only [map_one]; exact piGL.map_one
      map_mul' := fun g₁ g₂ ↦ by rw [← map_mul]; congr 1; funext i; simp [map_mul] }
  let ρ : Gal(New.Ω/F) →* GL (Fin 2) (FractionRing E.Hecke) := eGL.comp ρPi
  have hρ_entry : ∀ (g : Gal(New.Ω/F)) (a b : Fin 2) (i : ι),
      e ((ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) a b) i =
        algebraMap (O_i i) (K i) ((ρ_i i g : Matrix (Fin 2) (Fin 2) (O_i i)) a b) := fun g a b i ↦ by
    change e (e.symm ((ρPi g : Matrix (Fin 2) (Fin 2) (∀ j, K j)) a b)) i = _
    rw [e.apply_symm_apply]; simp [ρPi, piGL, mapGL]
  let Λ : Submodule E.Hecke (Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) :=
    { carrier := {X | ∀ (i : ι) (a b : Fin 2), e (X a b) i ∈ Set.range (algebraMap (O_i i) (K i))}
      add_mem' := fun {X Y} hX hY i a b ↦ by
        obtain ⟨x, hx⟩ := hX i a b; obtain ⟨y, hy⟩ := hY i a b
        exact ⟨x + y, by rw [map_add, hx, hy, Matrix.add_apply, map_add, Pi.add_apply]⟩
      zero_mem' := fun i a b ↦ ⟨0, by simp⟩
      smul_mem' := fun t {X} hX i a b ↦ by
        obtain ⟨x, hx⟩ := hX i a b
        refine ⟨eig_i i t * x, ?_⟩
        rw [map_mul, hx, Matrix.smul_apply, Algebra.smul_def, map_mul, Pi.mul_apply, heig_compat] }
  -- `Λ` is finitely generated over `E.O₀`, hence over `E.Hecke`
  have hΛ_fg : Λ.FG := by
    let Φ : (∀ i, Matrix (Fin 2) (Fin 2) (O_i i)) →ₗ[E.O₀]
        Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke) :=
      { toFun := fun M ↦ Matrix.of fun a b ↦ e.symm fun i ↦ algebraMap (O_i i) (K i) (M i a b)
        map_add' := fun M N ↦ Matrix.ext fun a b ↦ by
          change e.symm _ = e.symm _ + e.symm _; rw [← map_add]; congr 1; funext i; simp
        map_smul' := fun r M ↦ Matrix.ext fun a b ↦ by
          change e.symm _ = r • e.symm _; rw [← map_smul]; congr 1; funext i
          simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply E.O₀ (O_i i) (K i)] }
    have hΦ_range : (LinearMap.range Φ : Set (Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke))) =
        (Λ : Set (Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke))) := by
      ext X; simp only [SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨M, rfl⟩ i a b; refine ⟨M i a b, ?_⟩
        change algebraMap (O_i i) (K i) (M i a b) = e (e.symm _) i; rw [e.apply_symm_apply]
      · intro hX
        choose M hM using fun i a b ↦ hX i a b
        refine ⟨fun i ↦ Matrix.of (M i), Matrix.ext fun a b ↦ e.injective (funext fun i ↦ ?_)⟩
        change e (e.symm _) i = e (X a b) i; rw [e.apply_symm_apply]; exact hM i a b
    let eMat : (∀ i, Matrix (Fin 2) (Fin 2) (O_i i)) ≃ₗ[E.O₀] (∀ i : ι, Fin 2 → Fin 2 → O_i i) :=
      { toFun := fun M i a b ↦ M i a b
        invFun := fun f i ↦ Matrix.of (f i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite E.O₀ (∀ i, Matrix (Fin 2) (Fin 2) (O_i i)) :=
      Module.Finite.equiv eMat.symm
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := E.O₀) (M := ∀ i, Matrix (Fin 2) (Fin 2) (O_i i))
    refine ⟨S.image Φ, le_antisymm (Submodule.span_le.mpr ?_) fun X hX ↦ ?_⟩
    · intro X hX; obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
      exact hΦ_range.le ⟨M, rfl⟩
    · obtain ⟨M, rfl⟩ := hΦ_range.ge hX
      have hM : M ∈ Submodule.span E.O₀ (S : Set _) := hS ▸ Submodule.mem_top
      refine Submodule.span_induction
        (fun s hs ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ hs)))
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
        (fun r x _ hx ↦ by
          rw [map_smul, ← algebraMap_smul E.Hecke r (Φ x)]
          exact Submodule.smul_mem _ _ hx) hM
  have hρ_Λ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) ∈ Λ := fun g i a b ↦
    ⟨(ρ_i i g : Matrix (Fin 2) (Fin 2) (O_i i)) a b, (hρ_entry g a b i).symm⟩
  have hΛ_mul : ∀ X ∈ Λ, ∀ Y ∈ Λ, X * Y ∈ Λ := fun X hX Y hY i a b ↦ by
    choose x hx using fun c ↦ hX i a c; choose y hy using fun c ↦ hY i c b
    refine ⟨∑ c : Fin 2, x c * y c, ?_⟩
    rw [Matrix.mul_apply, map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [map_mul, map_mul, Pi.mul_apply, hx c, hy c]
  have hcont_Λ : ∀ n : ℕ, IsOpen {g : Gal(New.Ω/F) | ∃ y ∈ Λ,
      (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 = (2 : E.Hecke) ^ n • y} := by
    intro n
    choose M hM using fun i : ι ↦ exists_maxIdeal_pow_le_span_two_pow (O' := O_i i) n
    let U : Set Gal(New.Ω/F) := ⋂ i : ι, {g | ∀ a b : Fin 2,
      (ρ_i i g : Matrix (Fin 2) (Fin 2) (O_i i)) a b - (1 : Matrix (Fin 2) (Fin 2) (O_i i)) a b ∈
        IsLocalRing.maximalIdeal (O_i i) ^ M i}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ hcont i (M i)
    have hU_one : (1 : Gal(New.Ω/F)) ∈ U := Set.mem_iInter.mpr fun i a b ↦ by simp
    have hU_sub : ∀ h ∈ U, ∃ y ∈ Λ,
        (ρ h : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 = (2 : E.Hecke) ^ n • y := by
      intro h hh
      have hdiv : ∀ (i : ι) (a b : Fin 2), ∃ q : O_i i,
          (ρ_i i h : Matrix (Fin 2) (Fin 2) (O_i i)) a b -
            (1 : Matrix (Fin 2) (Fin 2) (O_i i)) a b = (2 : O_i i) ^ n * q := fun i a b ↦
        Ideal.mem_span_singleton.mp (hM i (Set.mem_iInter.mp hh i a b))
      choose q hq using hdiv
      refine ⟨Matrix.of fun a b ↦ e.symm fun i ↦ algebraMap (O_i i) (K i) (q i a b),
        fun i a b ↦ ⟨q i a b, by change algebraMap (O_i i) (K i) (q i a b) = e (e.symm _) i; rw [e.apply_symm_apply]⟩,
        Matrix.ext fun a b ↦ e.injective (funext fun i ↦ ?_)⟩
      rw [Matrix.sub_apply, map_sub, Pi.sub_apply, hρ_entry, Matrix.smul_apply, Algebra.smul_def,
        map_mul, Pi.mul_apply, heig_compat]
      change algebraMap (O_i i) (K i) ((ρ_i i h : Matrix (Fin 2) (Fin 2) (O_i i)) a b) -
          e ((1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) a b) i =
        algebraMap (O_i i) (K i) (eig_i i ((2 : E.Hecke) ^ n)) * e (e.symm _) i
      rw [e.apply_symm_apply, map_pow, map_ofNat, ← map_mul, ← hq i a b, map_sub]
      congr 1; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    rw [isOpen_iff_mem_nhds]
    intro g hg
    obtain ⟨y₁, hy₁, hgy₁⟩ := hg
    have hcoset : (fun h ↦ g * h) '' U ⊆ {g' | ∃ y ∈ Λ,
        (ρ g' : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 = (2 : E.Hecke) ^ n • y} := by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨y₂, hy₂, hhy₂⟩ := hU_sub h hh
      refine ⟨(ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) * y₂ + y₁,
        Λ.add_mem (hΛ_mul _ (hρ_Λ g) _ hy₂) hy₁, ?_⟩
      rw [map_mul, Units.val_mul, smul_add, ← Matrix.mul_smul, ← hhy₂, ← hgy₁, Matrix.mul_sub,
        Matrix.mul_one, sub_add_sub_cancel]
    have hnhds : (fun h ↦ g * h) '' U ∈ nhds g := by
      rw [← mul_one g]
      exact (Homeomorph.mulLeft g).isOpenMap U hU_open |>.mem_nhds ⟨1, hU_one, rfl⟩
    exact Filter.mem_of_superset hnhds hcoset
  refine
    { ρ := ρ
      lattice := Λ
      lattice_fg := hΛ_fg
      ρ_mem_lattice := hρ_Λ
      continuous := hcont_Λ
      unramified := fun v hvS hvT A hA g hg ↦ Units.ext <| Matrix.ext fun a b ↦ e.injective <|
        funext fun i ↦ by
          rw [hρ_entry, hunr i v hvS hvT A hA g hg]
          by_cases hab : a = b <;> simp [hab]
      frob_trace := fun v hvS hvT A hA σ hσ ↦ e.injective <| funext fun i ↦ by
        rw [Matrix.trace_fin_two, map_add, Pi.add_apply, hρ_entry, hρ_entry, ← map_add,
          ← Matrix.trace_fin_two, heig_compat]
        exact congrArg (algebraMap (O_i i) (K i)) (htrace i v hvS hvT A hA σ hσ)
      frob_det := fun v hvS hvT A hA σ hσ ↦ e.injective <| funext fun i ↦ by
        rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
          hρ_entry, hρ_entry, hρ_entry, hρ_entry, ← map_mul, ← map_mul, ← map_sub,
          ← Matrix.det_fin_two, heig_compat]
        exact congrArg (algebraMap (O_i i) (K i)) (hdet i v hvS hvT A hA σ hσ)
      irreducible := fun w hw ↦ funext fun j ↦ e.injective <| funext fun i ↦ by
        by_contra hne
        let wi : Fin 2 → K i := fun k ↦ e (w k) i
        have hwi_ne : wi ≠ 0 := fun h0 ↦ hne (by simpa [wi] using congrFun h0 j)
        obtain ⟨g, hg⟩ := hirr i wi hwi_ne
        obtain ⟨a, ha⟩ := hw g
        refine hg (e a i) (funext fun r ↦ ?_)
        have hr := congrArg (fun z ↦ e z i) (congrFun ha r)
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          map_add, map_mul, Pi.add_apply, Pi.mul_apply, hρ_entry] at hr ⊢
        exact hr
      ordinary := fun v hvS A hA ↦ by
        choose Mi hMi using fun i : ι ↦ hord i v hvS A hA
        refine ⟨eGL (piGL Mi), fun g hg ↦ ?_⟩
        have hconj_entry : ∀ a b i,
            e ((((eGL (piGL Mi))⁻¹ * ρ g * eGL (piGL Mi) : GL (Fin 2) (FractionRing E.Hecke)) :
              Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) a b) i =
            (((Mi i)⁻¹ * ((mapGL (algebraMap (O_i i) (K i))).comp (ρ_i i)) g * Mi i :
              GL (Fin 2) (K i)) : Matrix (Fin 2) (Fin 2) (K i)) a b := fun a b i ↦ by
          have h1 : (eGL (piGL Mi))⁻¹ * ρ g * eGL (piGL Mi) =
              eGL ((piGL Mi)⁻¹ * ρPi g * piGL Mi) := by
            simp only [ρ, MonoidHom.comp_apply, ← map_inv, ← map_mul]
          rw [h1]
          change e (e.symm _) i = _
          rw [e.apply_symm_apply]
          have h2 : (piGL Mi)⁻¹ * ρPi g * piGL Mi =
              piGL fun j ↦ (Mi j)⁻¹ * mapGL (algebraMap (O_i j) (K j)) (ρ_i j g) * Mi j := by
            simp only [ρPi, MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul]
            congr 1
          rw [h2]; simp [piGL]
        refine ⟨e.injective (funext fun i ↦ by rw [hconj_entry 0 1 i, (hMi i g hg).1]; simp),
          fun hi ↦ e.injective (funext fun i ↦ by rw [hconj_entry 0 0 i, (hMi i g hg).2.1 hi]; simp),
          fun hf ↦ e.injective (funext fun i ↦ by rw [hconj_entry 0 0 i, (hMi i g hg).2.2 hf, heig_compat])⟩ }

end DyadicGlue

end Lib.BrumerStark.Galois
