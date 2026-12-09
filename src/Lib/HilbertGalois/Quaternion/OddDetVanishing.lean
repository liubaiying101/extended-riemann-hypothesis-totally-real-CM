module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
public import Lib.HilbertModularForms.Hecke.CosetDecomp
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Odd `v_{𝔭₀}(det g)` invariance and vanishing of central and parabolic-unipotent orbits

Establishes `Z(𝔸_F^f)`-invariance of `HasOddDetOrd v₀`, vanishing of central and
parabolic/unipotent orbits, and odd-det support of `φ = e_ψ ⋆ U_{𝔭₀}^{2m+1} ⋆ (∏ Q_𝔭(U_𝔭)) ⋆ P(T_𝔮)`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

/-- The `v₀`-adic valuation of `det g` and its parity predicates on `GL₂(𝔸_F^f)`. -/
def detOrdAt (v₀ : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℤ := adicOrd g.det v₀
def HasOddDetOrd (v₀ : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop :=
  Odd (detOrdAt v₀ g)
def HasEvenDetOrd (v₀ : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop :=
  Even (detOrdAt v₀ g)

/-- A matrix `γ ∈ GL₂(F)` is central or parabolic/unipotent if `charpoly γ = (X - μ)²`. -/
def IsCentralOrParabolic (γ : GL (Fin 2) F) : Prop :=
  ∃ μ : F, (γ : Matrix (Fin 2) (Fin 2) F).charpoly = (Polynomial.X - Polynomial.C μ) ^ 2

/-- Support parity predicates and `K`-bi-invariant test functions on `GL₂(𝔸_F^f)`. -/
def SupportedOnOddDet (v₀ : HeightOneSpectrum (𝓞 F)) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : Prop :=
  ∀ g, φ g ≠ 0 → HasOddDetOrd v₀ g
def SupportedOnEvenDet (v₀ : HeightOneSpectrum (𝓞 F)) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : Prop :=
  ∀ g, φ g ≠ 0 → HasEvenDetOrd v₀ g
def IsGL2TestFn (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : Prop :=
  (∀ u ∈ K, ∀ g, φ (u * g) = φ g) ∧ (∀ u ∈ K, ∀ g, φ (g * u) = φ g) ∧
    Set.Finite {q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K | φ q.out ≠ 0}

/-- Convolution `(φ₁ ⋆_K φ₂)(g) = ∑_{q ∈ G/K} φ₁(q.out) φ₂(q.out⁻¹ g)` and iterated power. -/
def gl2Conv (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ :=
  fun g ↦ ∑' q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K, φ₁ q.out * φ₂ (q.out⁻¹ * g)
def gl2ConvPow (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : ℕ → (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ)
  | 0 => Set.indicator (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1
  | n + 1 => gl2Conv K φ (gl2ConvPow K φ n)

/-- Hecke test function for `T_𝔮` / `U_𝔮` at weight `k` and level `K₁(𝔫)`. -/
def heckeTestFn (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ :=
  fun g ↦
    if g ∈ DoubleCoset.doubleCoset (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
        (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (K1 𝔫)
    then heckeNormFactor k 𝔮 else 0

/-- Central-character projector test function `e_ψ = |G_𝔫⁺|⁻¹ ∑_{c ∈ G_𝔫⁺} ψ(c)⁻¹ 1_{S(c) K₁(𝔫)}`. -/
def charProjTestFn (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫)) :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ :=
  fun g ↦ ((Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹) *
    ∑' c : NarrowRayClassGroup 𝔫, ((ψ c)⁻¹ : ℂ) *
      if g ∈ (fun u ↦ scalarGL (primeToIdele 𝔫 (rep c)) * u) '' (K1 𝔫 : Set _) then 1 else 0

/-- Action of a `GL₂(𝔸_F^f)` test function `φ` on `AdelicFn F` and its linear map. -/
def gl2ConvOp (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (f : AdelicFn F) : AdelicFn F :=
  fun z g ↦ ∑' q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K, φ q.out * f z (g * q.out)
def gl2ConvLin (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn K φ) :
    AdelicFn F →ₗ[ℂ] AdelicFn F where
  toFun := gl2ConvOp K φ
  map_add' f₁ f₂ := by
    ext z g
    have hs (f : AdelicFn F) :
        Summable (fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K ↦ φ q.out * f z (g * q.out)) :=
      summable_of_ne_finset_zero (s := hφ.2.2.toFinset) fun q hq ↦ by
        simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
    simpa [gl2ConvOp, mul_add] using Summable.tsum_add (hs f₁) (hs f₂)
  map_smul' c f := by
    ext z g
    simp only [gl2ConvOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
          simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
        tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
          simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Invariance lemmas and vanishing of central & parabolic/unipotent orbits -/

theorem detOrdAt_mul (v₀ : HeightOneSpectrum (𝓞 F)) (g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    detOrdAt v₀ (g₁ * g₂) = detOrdAt v₀ g₁ + detOrdAt v₀ g₂ := by
  simp [detOrdAt]

theorem detOrdAt_conj (v₀ : HeightOneSpectrum (𝓞 F)) (h g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    detOrdAt v₀ (h⁻¹ * g * h) = detOrdAt v₀ g := by
  simp [detOrdAt, add_comm]

theorem detOrdAt_scalar (v₀ : HeightOneSpectrum (𝓞 F)) (z : 𝔸ᶠ[𝓞 F, F]ˣ) :
    detOrdAt v₀ (scalarGL z) = 2 * adicOrd z v₀ := by
  have hdet : (scalarGL z).det = z ^ 2 := by
    apply Units.ext
    change Matrix.det ((Matrix.GeneralLinearGroup.scalar (Fin 2) z : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = (z : 𝔸ᶠ[𝓞 F, F]) ^ 2
    simp [sq]
  rw [detOrdAt, hdet, adicOrd_pow]
  norm_num

theorem hasOddDetOrd_mul_scalar (v₀ : HeightOneSpectrum (𝓞 F))
    (z : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    HasOddDetOrd v₀ (scalarGL z * g) ↔ HasOddDetOrd v₀ g := by
  rw [HasOddDetOrd, HasOddDetOrd, detOrdAt_mul, detOrdAt_scalar,
    ← Int.not_even_iff_odd, ← Int.not_even_iff_odd, Int.even_add]
  simp

theorem detOrdAt_mem_K1 (v₀ : HeightOneSpectrum (𝓞 F)) (𝔫 : (Ideal (𝓞 F))⁰)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) : detOrdAt v₀ u = 0 := by
  have hdet : u.det ∈ integralUnits (𝓞 F) F := by
    rw [← det_K1 𝔫]
    exact Subgroup.mem_map_of_mem _ hu
  exact adicOrd_eq_zero_iff.mpr (mem_integralUnits_iff.mp hdet v₀)

theorem isCentralOrParabolic_of_scalar (z : Fˣ) :
    IsCentralOrParabolic (Matrix.GeneralLinearGroup.scalar (Fin 2) z) := by
  let _ := ‹NumberField F›
  refine ⟨z, ?_⟩
  simp [Matrix.charpoly, Matrix.charmatrix, sq]

theorem hasEvenDetOrd_diagEmb_of_isCentralOrParabolic (v₀ : HeightOneSpectrum (𝓞 F))
    {γ : GL (Fin 2) F} (hγ : IsCentralOrParabolic γ) : HasEvenDetOrd v₀ (diagEmb γ) := by
  obtain ⟨μ, hμ⟩ := hγ
  have h0 : Polynomial.eval 0 ((γ : Matrix (Fin 2) (Fin 2) F).charpoly) =
      ((γ : Matrix (Fin 2) (Fin 2) F)).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    have hmap : (Polynomial.evalRingHom 0).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F).charmatrix =
        -(γ : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [hmap, Matrix.det_neg, Fintype.card_fin]; simp
  have hdet_eq : (γ.det : F) = μ ^ 2 := by
    change ((γ : Matrix (Fin 2) (Fin 2) F)).det = μ ^ 2
    rw [← h0, hμ]; simp [sq]
  have hμ0 : μ ≠ 0 := fun h0 ↦
    γ.det.ne_zero (by rw [show (γ.det : F) = μ ^ 2 from hdet_eq, h0, zero_pow two_ne_zero])
  let u : Fˣ := Units.mk0 μ hμ0
  have hdiag_det : (diagEmb γ).det = (Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom u) ^ 2 := by
    apply Units.ext
    change ((algebraMap F 𝔸ᶠ[𝓞 F, F]).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det = _
    rw [← RingHom.map_det, show (γ : Matrix (Fin 2) (Fin 2) F).det = (u : F) ^ 2 from hdet_eq,
      map_pow]
    simp [u]
  refine ⟨adicOrd (Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom u) v₀, ?_⟩
  rw [detOrdAt, hdiag_det, adicOrd_pow]; push_cast; ring

/-- **Central and parabolic/unipotent orbital vanishing** for odd-det test functions `φ`. -/
theorem eq_zero_of_isCentralOrParabolic (v₀ : HeightOneSpectrum (𝓞 F))
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hodd : SupportedOnOddDet v₀ φ)
    {γ : GL (Fin 2) F} (hγ : IsCentralOrParabolic γ)
    (z : 𝔸ᶠ[𝓞 F, F]ˣ) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    φ (scalarGL z * (h⁻¹ * diagEmb γ * h)) = 0 := by
  by_contra hne
  have h1 : HasOddDetOrd v₀ (scalarGL z * (h⁻¹ * diagEmb γ * h)) := hodd _ hne
  rw [hasOddDetOrd_mul_scalar] at h1
  have h2 : HasOddDetOrd v₀ (diagEmb γ) := by
    simpa [HasOddDetOrd, detOrdAt_conj] using h1
  exact (Int.not_odd_iff_even.mpr (hasEvenDetOrd_diagEmb_of_isCentralOrParabolic v₀ hγ)) h2

/-! ### Parity preservation under convolution and odd-determinant test operators -/

private lemma exists_mul_of_gl2Conv_ne_zero {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : gl2Conv K φ₁ φ₂ g ≠ 0) :
    ∃ x y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], φ₁ x ≠ 0 ∧ φ₂ y ≠ 0 ∧ x * y = g := by
  by_contra hnone
  push Not at hnone
  apply hg
  have hzero : ∀ q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K, φ₁ q.out * φ₂ (q.out⁻¹ * g) = 0 := by
    intro q
    by_contra hq
    simp only [mul_eq_zero, not_or] at hq
    exact hnone q.out (q.out⁻¹ * g) hq.1 hq.2 (by simp)
  simp [gl2Conv, hzero]

theorem supportedOnOddDet_gl2Conv_odd_even (v₀ : HeightOneSpectrum (𝓞 F))
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (h₁ : SupportedOnOddDet v₀ φ₁) (h₂ : SupportedOnEvenDet v₀ φ₂) :
    SupportedOnOddDet v₀ (gl2Conv K φ₁ φ₂) := by
  intro g hg
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_of_gl2Conv_ne_zero hg
  rw [HasOddDetOrd, detOrdAt_mul]
  exact (h₁ x hx).add_even (h₂ y hy)

theorem supportedOnEvenDet_gl2Conv_even_even (v₀ : HeightOneSpectrum (𝓞 F))
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (h₁ : SupportedOnEvenDet v₀ φ₁) (h₂ : SupportedOnEvenDet v₀ φ₂) :
    SupportedOnEvenDet v₀ (gl2Conv K φ₁ φ₂) := by
  intro g hg
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_of_gl2Conv_ne_zero hg
  rw [HasEvenDetOrd, detOrdAt_mul]
  exact (h₁ x hx).add (h₂ y hy)

private lemma supportedOnOddDet_gl2Conv_even_odd (v₀ : HeightOneSpectrum (𝓞 F))
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (h₁ : SupportedOnEvenDet v₀ φ₁) (h₂ : SupportedOnOddDet v₀ φ₂) :
    SupportedOnOddDet v₀ (gl2Conv K φ₁ φ₂) := by
  intro g hg
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_of_gl2Conv_ne_zero hg
  rw [HasOddDetOrd, detOrdAt_mul]
  exact (h₁ x hx).add_odd (h₂ y hy)

private lemma supportedOnEvenDet_gl2Conv_odd_odd (v₀ : HeightOneSpectrum (𝓞 F))
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (h₁ : SupportedOnOddDet v₀ φ₁) (h₂ : SupportedOnOddDet v₀ φ₂) :
    SupportedOnEvenDet v₀ (gl2Conv K φ₁ φ₂) := by
  intro g hg
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_of_gl2Conv_ne_zero hg
  rw [HasEvenDetOrd, detOrdAt_mul]
  exact (h₁ x hx).add_odd (h₂ y hy)

theorem supportedOnOddDet_gl2ConvPow_odd (v₀ : HeightOneSpectrum (𝓞 F))
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (hK : ∀ u ∈ K, HasEvenDetOrd v₀ u)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : SupportedOnOddDet v₀ φ) (m : ℕ) :
    SupportedOnOddDet v₀ (gl2ConvPow K φ (2 * m + 1)) := by
  induction m with
  | zero =>
    have h0 : SupportedOnEvenDet v₀ (gl2ConvPow K φ 0) := by
      intro g hg
      by_cases hgK : g ∈ (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
      · exact hK g hgK
      · simp [gl2ConvPow, Set.indicator_of_notMem hgK] at hg
    simpa [gl2ConvPow] using supportedOnOddDet_gl2Conv_odd_even v₀ K hφ h0
  | succ m ih =>
    have h_even : SupportedOnEvenDet v₀ (gl2Conv K φ (gl2ConvPow K φ (2 * m + 1))) :=
      supportedOnEvenDet_gl2Conv_odd_odd v₀ K hφ ih
    have h_odd : SupportedOnOddDet v₀ (gl2Conv K φ (gl2Conv K φ (gl2ConvPow K φ (2 * m + 1)))) :=
      supportedOnOddDet_gl2Conv_odd_even v₀ K hφ h_even
    simpa [Nat.mul_succ, add_assoc, gl2ConvPow] using h_odd

private lemma detOrdAt_heckeTestFn_ne_zero {k : ℤ} {𝔫 𝔮 𝔭₀ : (Ideal (𝓞 F))⁰}
    (h𝔭₀ : 𝔭₀.1.IsPrime) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : heckeTestFn k 𝔫 𝔮 g ≠ 0) :
    detOrdAt (primePlace 𝔭₀ h𝔭₀) g =
      FractionalIdeal.count F (primePlace 𝔭₀ h𝔭₀) (FractionalIdeal.mk0 F 𝔮 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hmem : g ∈ DoubleCoset.doubleCoset (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
      (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (K1 𝔫) := by
    by_contra hnot
    exact hg (by simp [heckeTestFn, hnot])
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have hdiag : detOrdAt (primePlace 𝔭₀ h𝔭₀)
      (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1) =
      adicOrd (idealIdele (FractionalIdeal.mk0 F 𝔮)) (primePlace 𝔭₀ h𝔭₀) := by
    have hdet : (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1).det =
        idealIdele (FractionalIdeal.mk0 F 𝔮) := by
      apply Units.ext
      change Matrix.det (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1 :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = _
      simp [diagGL, Matrix.det_diagonal]
    rw [detOrdAt, hdet]
  rw [detOrdAt_mul, detOrdAt_mul, detOrdAt_mem_K1 _ 𝔫 hk₁, detOrdAt_mem_K1 _ 𝔫 hk₂,
    zero_add, add_zero, hdiag, ← count_coe_toFractionalIdeal, toFractionalIdeal_idealIdele,
    FractionalIdeal.coe_mk0]

theorem supportedOnOddDet_heckeTestFn_self (k : ℤ) (𝔫 𝔭₀ : (Ideal (𝓞 F))⁰)
    (h𝔭₀ : 𝔭₀.1.IsPrime) :
    SupportedOnOddDet (primePlace 𝔭₀ h𝔭₀) (heckeTestFn k 𝔫 𝔭₀) := by
  intro g hg
  rw [HasOddDetOrd, detOrdAt_heckeTestFn_ne_zero h𝔭₀ hg]
  have hmk : (FractionalIdeal.mk0 F 𝔭₀ : FractionalIdeal (𝓞 F)⁰ F) =
      ((primePlace 𝔭₀ h𝔭₀).asIdeal : FractionalIdeal (𝓞 F)⁰ F) := rfl
  rw [hmk, FractionalIdeal.count_self]
  exact odd_one

theorem supportedOnEvenDet_heckeTestFn_ne (k : ℤ) (𝔫 𝔭₀ 𝔮 : (Ideal (𝓞 F))⁰)
    (h𝔭₀ : 𝔭₀.1.IsPrime) (h𝔮 : 𝔮.1.IsPrime) (hne : 𝔮 ≠ 𝔭₀) :
    SupportedOnEvenDet (primePlace 𝔭₀ h𝔭₀) (heckeTestFn k 𝔫 𝔮) := by
  intro g hg
  rw [HasEvenDetOrd, detOrdAt_heckeTestFn_ne_zero h𝔭₀ hg]
  have hzero : FractionalIdeal.count F (primePlace 𝔭₀ h𝔭₀)
      (FractionalIdeal.mk0 F 𝔮 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
    rw [FractionalIdeal.coe_mk0]
    refine (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔮.2)).mpr ?_
    intro hdvd
    apply hne
    ext : 1
    exact (h𝔮.isMaximal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)).eq_of_le
      h𝔭₀.ne_top (Ideal.le_of_dvd hdvd)
  rw [hzero]
  exact Even.zero

theorem supportedOnEvenDet_charProjTestFn (v₀ : HeightOneSpectrum (𝓞 F)) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫)) :
    SupportedOnEvenDet v₀ (charProjTestFn 𝔫 ψ rep) := by
  intro g hg
  have hex : ∃ c : NarrowRayClassGroup 𝔫,
      g ∈ (fun u ↦ scalarGL (primeToIdele 𝔫 (rep c)) * u) '' (K1 𝔫 : Set _) := by
    by_contra hnone
    push Not at hnone
    have hzero : (fun c : NarrowRayClassGroup 𝔫 ↦ ((ψ c)⁻¹ : ℂ) *
        if g ∈ (fun u ↦ scalarGL (primeToIdele 𝔫 (rep c)) * u) '' (K1 𝔫 : Set _) then 1 else 0) =
        fun _ ↦ 0 := by
      ext c; split_ifs with h <;> [exact absurd h (hnone c); simp]
    exact hg (by rw [charProjTestFn, hzero]; simp)
  obtain ⟨c, u, hu, rfl⟩ := hex
  rw [HasEvenDetOrd, detOrdAt_mul, detOrdAt_scalar, detOrdAt_mem_K1 v₀ 𝔫 hu, add_zero]
  exact even_two_mul _

/-- **Audit B M1 support theorem**: `φ = e_ψ ⋆ U_{𝔭₀}^{2m+1} ⋆ φ_even` is supported on
`HasOddDetOrd (primePlace 𝔭₀ h𝔭₀)`. -/
theorem supportedOnOddDet_auditM1_testFn (k : ℤ) (𝔫 𝔭₀ : (Ideal (𝓞 F))⁰) (h𝔭₀ : 𝔭₀.1.IsPrime)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    (m : ℕ) {φ_even : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (heven : SupportedOnEvenDet (primePlace 𝔭₀ h𝔭₀) φ_even) :
    SupportedOnOddDet (primePlace 𝔭₀ h𝔭₀)
      (gl2Conv (K1 𝔫) (charProjTestFn 𝔫 ψ rep)
        (gl2Conv (K1 𝔫) (gl2ConvPow (K1 𝔫) (heckeTestFn k 𝔫 𝔭₀) (2 * m + 1)) φ_even)) := by
  have hK : ∀ u ∈ K1 𝔫, HasEvenDetOrd (primePlace 𝔭₀ h𝔭₀) u := fun u hu ↦ by
    rw [HasEvenDetOrd, detOrdAt_mem_K1 _ 𝔫 hu]
    exact Even.zero
  have hpow : SupportedOnOddDet (primePlace 𝔭₀ h𝔭₀)
      (gl2ConvPow (K1 𝔫) (heckeTestFn k 𝔫 𝔭₀) (2 * m + 1)) :=
    supportedOnOddDet_gl2ConvPow_odd _ (K1 𝔫) hK (supportedOnOddDet_heckeTestFn_self k 𝔫 𝔭₀ h𝔭₀) m
  exact supportedOnOddDet_gl2Conv_even_odd _ (K1 𝔫)
    (supportedOnEvenDet_charProjTestFn _ 𝔫 ψ rep)
    (supportedOnOddDet_gl2Conv_odd_even _ (K1 𝔫) hpow heven)

/-- Central orbital vanishing on a definite quaternion algebra `D` for odd-`v₀(nrd)` test functions. -/
theorem quatOrbitalTerm_one_eq_zero_of_oddNrd [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (K : Subgroup D.QuatAdelic) (v₀ : New.FinPlace F)
    {φ : D.QuatAdelic → ℂ} (hodd : ∀ g, φ g ≠ 0 → Odd (adicOrd (D.adelicNrd g) v₀)) :
    quatOrbitalTerm D k K φ (ConjClasses.mk 1) = 0 := by
  unfold quatOrbitalTerm
  have hterm (q : QuatDoubleCoset D K)
      (γ : {x : D.Carrierˣ ⧸ D.centerUnitsIn K //
        ConjClasses.mk (QuotientGroup.map (D.centerUnitsIn K) D.centerUnits (MonoidHom.id _)
          inf_le_left x) = ConjClasses.mk 1}) :
      φ (q.out⁻¹ * D.diagEmb γ.1.out * q.out) = 0 := by
    have hconj : QuotientGroup.map (D.centerUnitsIn K) D.centerUnits (MonoidHom.id _)
        inf_le_left γ.1 = 1 := isConj_one_left.mp (Quotient.eq.mp γ.2)
    have hmk : (QuotientGroup.mk (s := D.centerUnits) γ.1.out : D.Carrierˣ ⧸ D.centerUnits) = 1 := by
      rwa [← QuotientGroup.out_eq' γ.1] at hconj
    obtain ⟨a, ha⟩ : γ.1.out ∈ D.centerUnits := by simpa using QuotientGroup.eq.mp hmk
    have hnrd : D.nrd γ.1.out.val = (a : F) ^ 2 := by
      rw [← ha]; change quatNrd (algebraMap F D.Carrier (a : F)) = (a : F) ^ 2
      simp [quatNrd, QuaternionAlgebra.coe_algebraMap, sq]
    let z : (New.𝔸f F)ˣ := Units.map (algebraMap F (New.𝔸f F)).toMonoidHom a
    have hadelic : D.adelicNrd (q.out⁻¹ * D.diagEmb γ.1.out * q.out) = z ^ 2 := by
      rw [map_mul, map_mul, map_inv, mul_comm (D.adelicNrd q.out)⁻¹ _, mul_assoc,
        inv_mul_cancel, mul_one]
      apply Units.ext
      change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.out.val) = _
      have hquat : quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.out.val) =
          algebraMap F (New.𝔸f F) (D.nrd γ.1.out.val) := by simp [quatNrd, quatMap]
      rw [hquat, hnrd, map_pow]; simp [z]
    by_contra hne
    have hodd' := hodd _ hne
    rw [hadelic, adicOrd_pow] at hodd'
    exact (Int.not_odd_iff_even.mpr (even_two_mul _)) (by simpa using hodd')
  simp [hterm]

end Lib.HilbertGalois
