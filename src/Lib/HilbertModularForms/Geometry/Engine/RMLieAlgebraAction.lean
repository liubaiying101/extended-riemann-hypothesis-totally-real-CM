module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMLieChartHelpers
import Lib.HilbertModularForms.Geometry.Engine.RMLieDualHelpers
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Lie Algebra Action of `𝓞_F` and the Open Rapoport Locus on `U_ab`

Defines the concrete open Rapoport locus `rmRapoportOpen X : X.U_ab.toScheme.Opens`
where `Lie(A)` is locally free of rank `1` over `𝓞_S ⊗_ℤ 𝓞_F`, proves the generic characteristic
polynomial identity on affine Lie charts via density of `X.ηU X.τ₀`, proves that every complex
point `X.ηU τ` lands in `rmRapoportOpen X`, proves `rmRapoportOpen X = ⊤` whenever
`IsUnit (NumberField.discr F : O)`, and extracts a cyclic dual generator `λ₀` at every geometric
point of `rmRapoportOpen X` using the `DelignePappas` Frobenius-algebra splitting.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Matrix NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Open Rapoport locus `rmRapoportOpen X ⊆ X.U_ab.toScheme`: union of affine opens `W` carrying a
Lie chart `(V, z, m)` of `X.A_U` and a vector `v` generating `Lie(X.A_U)|_W` freely of rank `1`
over `Γ(W) ⊗_ℤ 𝓞 F`. -/
def rmRapoportOpen {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) : X.U_ab.toScheme.Opens :=
  sSup {W : X.U_ab.toScheme.Opens | ∃ (hW : IsAffineOpen W)
    (V : X.A_U.left.Opens)
    (z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V))
    (m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(X.U_ab.toScheme, W))
    (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F))
    (v : Fin (Module.finrank ℚ F) → Γ(X.U_ab.toScheme, W)),
    IsLieChart X.A_U hW.fromSpec V z m ∧
    IsUnit (Matrix.of fun k j ↦ (m (b j) *ᵥ v) k).det}


private lemma mem_rmRapoportOpen_of_det_ne_zero {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {W : X.U_ab.toScheme.Opens} (hW : IsAffineOpen W)
    {V : X.A_U.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(X.U_ab.toScheme, W)}
    (hlie : IsLieChart X.A_U hW.fromSpec V z m) (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F))
    (v : Fin (Module.finrank ℚ F) → Γ(X.U_ab.toScheme, W)) {K : Type} [Field K] {t : Spec (.of K) ⟶ X.U_ab.toScheme}
    {φ : Γ(X.U_ab.toScheme, W) ⟶ .of K} (ht : Spec.map φ ≫ hW.fromSpec = t)
    (hdet : φ.hom ((Matrix.of fun k j ↦ (m (b j) *ᵥ v) k).det) ≠ 0) :
    t (IsLocalRing.closedPoint K) ∈ rmRapoportOpen X := by
  let f := (Matrix.of fun k j ↦ (m (b j) *ᵥ v) k).det
  obtain ⟨hlie', hunit'⟩ := isLieChart_basicOpen hW hlie b v
  exact TopologicalSpace.Opens.mem_sSup.mpr ⟨X.U_ab.toScheme.basicOpen f,
    ⟨hW.basicOpen f, V, z, _, b, _, hlie', hunit'⟩, landsIn_iff_mem.mp (landsIn_basicOpen_of_fromSpec hW ht f hdet)⟩


theorem exists_isLieChart_affine_mem {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (x : X.U_ab.toScheme) :
    ∃ (W : X.U_ab.toScheme.Opens) (hW : IsAffineOpen W) (_ : x ∈ W)
      (V : X.A_U.left.Opens) (z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V))
      (m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(X.U_ab.toScheme, W)),
      IsLieChart X.A_U hW.fromSpec V z m ∧
      m 1 = 1 ∧ (∀ a c, m (a + c) = m a + m c) ∧ (∀ a c, m (a * c) = m a * m c) := by
  obtain ⟨V, z, hxV, hz⟩ := exists_isEtaleChart ((AddMonObj.zero (X := X.A_U)).left x) X.relDim
  obtain ⟨W, hW, hxW, hW_le⟩ := exists_isAffineOpen_mem_and_subset (U := (AddMonObj.zero (X := X.A_U)).left ⁻¹ᵁ V) hxV
  obtain ⟨m, hlie⟩ := isLieChart_of_etale_zero_preimage hW hz hW_le
  exact ⟨W, hW, hxW, V, z, m, hlie, ringHom_of_isLieChart hlie⟩

theorem rmLieChart_generic_charpoly {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {W : X.U_ab.toScheme.Opens} (hW : IsAffineOpen W) (hWne : (W : Set X.U_ab.toScheme).Nonempty)
    {V : X.A_U.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(X.U_ab.toScheme, W)}
    (hlie : IsLieChart X.A_U hW.fromSpec V z m)
    (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F))
    {R : Type} [CommRing R] (φ : Γ(X.U_ab.toScheme, W) →+* R)
    (c : Fin (Module.finrank ℚ F) → R) :
    (∑ j, c j • (m (b j)).map φ).charpoly =
      (∑ j, c j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom R)).charpoly := by
  let g := Module.finrank ℚ F
  obtain ⟨u, hmem⟩ := X.τ₀_dense.exists_mem_open W.isOpen hWne
  obtain ⟨ψ₀, hψ₀⟩ := landsIn_opensRange.mp (by rw [hW.opensRange_fromSpec]; exact landsIn_iff_mem.mpr hmem)
  have hred : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1; isReduced_of_isOpenImmersion X.U_ab.ι
  have hψ₀_inj : Function.Injective ψ₀.hom := (injective_iff_map_eq_zero ψ₀.hom).mpr fun s hs ↦ by
    have h_eq := IsSeparatingFamily.pointFn_ext ⟨hred, X.τ₀_dense⟩
      (PointFn.isRegularOn_ofSection s) (PointFn.isRegularOn_ofSection 0)
      (fun _ _ ↦ by
        have h0 : Spec.map ψ₀ ≫ hW.fromSpec = X.ηU X.τ₀ := hψ₀
        rw [← h0, PointFn.ofSection_map_fromSpec hW, PointFn.ofSection_map_fromSpec hW, map_zero, hs])
      _ hW.fromSpec (landsIn_fromSpec hW (𝟙 _))
    rw [← Category.id_comp hW.fromSpec, ← Spec.map_id, PointFn.ofSection_map_fromSpec hW,
      PointFn.ofSection_map_fromSpec hW, map_zero] at h_eq
    simpa using h_eq
  obtain ⟨D, hD⟩ := rmChartLinearEquiv X X.τ₀ (isLieChart_map hψ₀ hlie)
  obtain ⟨E, hE, -⟩ := rmBasisEquiv b
  have hQ_conj (d : Fin g → ℂ) :
      (∑ j, d j • (m (b j)).map ψ₀.hom).charpoly =
        (∑ j, d j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom ℂ)).charpoly := by
    let T₁ : Module.End ℂ (Fin g → ℂ) := (∑ j, d j • (m (b j)).map ψ₀.hom).mulVecLin
    let T₂ : Module.End ℂ (Fin g → ℂ) := (∑ j, d j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom ℂ)).mulVecLin
    have hT : T₁ = (E.trans D).conj T₂ := LinearMap.ext fun v ↦ by
      dsimp only [T₁, T₂]
      rw [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, Function.comp_apply, Function.comp_apply, LinearEquiv.trans_apply,
        LinearEquiv.trans_symm, LinearEquiv.trans_apply, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.sum_mulVec, Matrix.sum_mulVec, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, map_smul, map_smul, ← hE, hD,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [← Matrix.charpoly_toLin' _, ← Matrix.charpoly_toLin' _]
    change T₁.charpoly = T₂.charpoly; rw [hT, LinearEquiv.charpoly_conj]
  let PR := MvPolynomial (Fin g) Γ(X.U_ab.toScheme, W)
  let lhsP : Polynomial PR :=
    (∑ j, (MvPolynomial.X j : PR) • (m (b j)).map (MvPolynomial.C : _ →+* PR)).charpoly
  let rhsP : Polynomial PR :=
    (∑ j, (MvPolynomial.X j : PR) • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom PR)).charpoly
  have hev {S : Type} [CommRing S] (f : Γ(X.U_ab.toScheme, W) →+* S) (v : Fin g → S) :
      Polynomial.map (MvPolynomial.eval₂Hom f v) lhsP = (∑ j, v j • (m (b j)).map f).charpoly ∧
      Polynomial.map (MvPolynomial.eval₂Hom f v) rhsP =
        (∑ j, v j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom S)).charpoly := by
    dsimp only [lhsP, rhsP]; rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
    refine ⟨congrArg Matrix.charpoly ?_, congrArg Matrix.charpoly ?_⟩
    · ext; simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    · ext; simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, MvPolynomial.eval₂Hom_X', eq_intCast, map_intCast]
  have hP_eq : lhsP = rhsP := AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ MvPolynomial.map_injective ψ₀.hom hψ₀_inj
    (MvPolynomial.funext fun d ↦ by
      have h_map (Q : Polynomial PR) :
          MvPolynomial.eval d (MvPolynomial.map ψ₀.hom (Q.coeff k)) =
            (Q.map (MvPolynomial.eval₂Hom ψ₀.hom d)).coeff k := by
        rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_map]
        exact congrArg (fun f : PR →+* ℂ ↦ (Q.map f).coeff k)
          (RingHom.ext fun q ↦ MvPolynomial.eval_map ψ₀.hom d q)
      change MvPolynomial.eval d (MvPolynomial.map ψ₀.hom (lhsP.coeff k)) =
        MvPolynomial.eval d (MvPolynomial.map ψ₀.hom (rhsP.coeff k))
      rw [h_map, h_map, (hev ψ₀.hom d).1, (hev ψ₀.hom d).2, hQ_conj d]))
  have hres := congrArg (Polynomial.map (MvPolynomial.eval₂Hom φ c)) hP_eq
  rwa [(hev φ c).1, (hev φ c).2] at hres

theorem rmComplexPoint_landsIn_rmRapoportOpen {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) :
    LandsIn (X.ηU τ) (rmRapoportOpen X) := by
  obtain ⟨W, hW, hxW, V, z, m, hlie, -⟩ := exists_isLieChart_affine_mem X (X.ηU τ (IsLocalRing.closedPoint ℂ))
  obtain ⟨φ, hφ⟩ := landsIn_opensRange.mp (by rw [hW.opensRange_fromSpec]; exact landsIn_iff_mem.mpr hxW)
  obtain ⟨D, hD⟩ := rmChartLinearEquiv X τ (isLieChart_map hφ hlie)
  let b := rmIntBasis F; obtain ⟨E, -, hE_apply⟩ := rmBasisEquiv b; let g := Module.finrank ℚ F
  let Q : MvPolynomial (Fin g) Γ(X.U_ab.toScheme, W) :=
    (Matrix.of fun k j ↦ ∑ l, MvPolynomial.C (m (b j) k l) * MvPolynomial.X l).det
  have hQ_ne : Q.map φ.hom ≠ 0 := by
    intro h0
    have hmat : (Matrix.of fun k j ↦ ((m (b j)).map φ.hom *ᵥ D (fun _ ↦ 1)) k).det = 0 := by
      have h1 := congrArg (MvPolynomial.eval (D (fun _ ↦ 1))) h0
      rw [map_zero, MvPolynomial.eval_map] at h1
      change (MvPolynomial.eval₂Hom φ.hom (D fun _ ↦ 1)) Q = 0 at h1
      rw [← h1, RingHom.map_det]; congr 1; ext k j; simp [mulVec, dotProduct]
    have hvec (j : Fin g) : (m (b j)).map φ.hom *ᵥ D (fun _ ↦ 1) = D (E (Pi.single j 1)) := by
      rw [← hD]; congr 1; ext w; simp [rmIntAction, hE_apply, Pi.single_apply]
    have hli : LinearIndependent ℂ (fun j ↦ (m (b j)).map φ.hom *ᵥ D (fun _ ↦ 1)) := by
      simpa [hvec, Function.comp_def, Pi.basisFun_apply] using
        (Pi.basisFun ℂ (Fin g)).linearIndependent.map' (E.trans D).toLinearMap (LinearEquiv.ker _)
    have : Nonempty (Fin g) := ⟨⟨0, Module.finrank_pos⟩⟩
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun ℂ (Fin g))).mp
      ⟨hli, by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).span_eq⟩).ne_zero hmat
  have h_ex : ∃ n : Fin g → ℤ, MvPolynomial.eval (fun k ↦ (n k : ℂ)) (Q.map φ.hom) ≠ 0 := by
    by_contra! h; exact hQ_ne (MvPolynomial.funext_set (fun _ ↦ Set.range (Int.cast : ℤ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ by
        choose n hn using fun i ↦ hx i trivial
        rw [show x = fun i ↦ (n i : ℂ) from funext fun i ↦ (hn i).symm]; exact h n)
  obtain ⟨n₀, hn₀⟩ := h_ex
  refine landsIn_iff_mem.mpr (mem_rmRapoportOpen_of_det_ne_zero X hW hlie b (fun k ↦ (n₀ k : _)) hφ ?_)
  rw [MvPolynomial.eval_map] at hn₀
  change (MvPolynomial.eval₂Hom φ.hom (fun k ↦ (n₀ k : ℂ))) Q ≠ 0 at hn₀
  convert hn₀ using 2
  rw [RingHom.map_det, RingHom.map_det]; congr 1; ext k j; simp [mulVec, dotProduct]

theorem rmRapoportOpen_eq_top_of_isUnit_discr {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hdiscr : IsUnit (NumberField.discr F : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    rmRapoportOpen X = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨W, hW, hxW, V, z, m, hlie, hm1, hm_add, hm_mul⟩ := exists_isLieChart_affine_mem X x
  let q := hW.primeIdealOf ⟨x, hxW⟩; let K := FractionRing (Γ(X.U_ab.toScheme, W) ⧸ q.asIdeal)
  let φK₀ : Γ(X.U_ab.toScheme, W) →+* K :=
    (algebraMap (Γ(X.U_ab.toScheme, W) ⧸ q.asIdeal) K).comp (Ideal.Quotient.mk q.asIdeal)
  let φK : Γ(X.U_ab.toScheme, W) ⟶ .of K := ofHom φK₀
  let t : Spec (.of K) ⟶ X.U_ab.toScheme := Spec.map φK ≫ hW.fromSpec
  have htx : t (IsLocalRing.closedPoint K) = x := by
    have hq : Spec.map φK (IsLocalRing.closedPoint K) = q := PrimeSpectrum.ext (by
      change Ideal.comap φK₀ (IsLocalRing.closedPoint K).asIdeal = q.asIdeal
      rw [(Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint K).isPrime.ne_top, ← RingHom.ker_eq_comap_bot]
      exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk q.asIdeal)
        (IsFractionRing.injective (Γ(X.U_ab.toScheme, W) ⧸ q.asIdeal) K)).trans Ideal.mk_ker)
    change hW.fromSpec (Spec.map φK (IsLocalRing.closedPoint K)) = x; rw [hq, hW.fromSpec_primeIdealOf ⟨x, hxW⟩]
  have hdiscr_K : (NumberField.discr F : K) ≠ 0 := by
    let f : (.of O : CommRingCat) ⟶ .of K := Spec.preimage (t ≫ X.U_ab.ι ≫ C.scheme.hom)
    have h := (IsUnit.map (f.hom : O →+* K) hdiscr).ne_zero
    rwa [map_intCast] at h
  let g := Module.finrank ℚ F; let b := rmIntBasis F; let mK (a : 𝓞 F) := (m a).map φK.hom
  obtain ⟨vK, hdet_vK⟩ := exists_cyclic_vec_over_field hdiscr_K b mK
    (by simp [mK, hm1]) (fun a c ↦ by simp [mK, hm_add, Matrix.map_add])
    (fun a c ↦ by simp [mK, hm_mul, Matrix.map_mul]) (fun c ↦ rmLieChart_generic_charpoly X hW ⟨x, hxW⟩ hlie b φK.hom c)
  have h_each (k : Fin g) : ∃ a d : Γ(X.U_ab.toScheme, W), φK.hom d ≠ 0 ∧ φK.hom a = φK.hom d * vK k := by
    obtain ⟨a', d', hd', hq⟩ := IsFractionRing.div_surjective (A := Γ(X.U_ab.toScheme, W) ⧸ q.asIdeal) (vK k)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'; obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
    have hd0 : φK.hom d ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hd' (IsFractionRing.injective _ K (by rw [map_zero]; exact h))
    refine ⟨a, d, hd0, ?_⟩
    rw [← hq]; change φK.hom a = φK.hom d * (φK.hom a / φK.hom d); rw [mul_div_cancel₀ _ hd0]
  choose a da hda ha using h_each
  let d := ∏ k, da k; let v : Fin g → Γ(X.U_ab.toScheme, W) := fun k ↦ a k * ∏ l ∈ Finset.univ.erase k, da l
  have hv (k : Fin g) : φK.hom (v k) = φK.hom d * vK k := by
    simp only [v, d, map_mul, map_prod, ha k]
    rw [mul_comm (φK.hom (da k)) (vK k), mul_assoc, Finset.mul_prod_erase Finset.univ (fun l ↦ φK.hom (da l)) (Finset.mem_univ k), mul_comm]
  rw [← htx]; refine mem_rmRapoportOpen_of_det_ne_zero X hW hlie b v rfl ?_
  have hsmul : (φK.hom).mapMatrix (Matrix.of fun k j ↦ (m (b j) *ᵥ v) k) =
      φK.hom d • Matrix.of fun k j ↦ (mK (b j) *ᵥ vK) k := by
    ext k j; simp [mK, mulVec, dotProduct, hv, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [RingHom.map_det, hsmul, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero g (show φK.hom d ≠ 0 by simp [d, Finset.prod_ne_zero_iff, hda])) hdet_vK


section
open scoped TensorProduct
theorem exists_dual_generator_of_landsIn_rmRapoportOpen {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : LandsIn x₀ (rmRapoportOpen X)) :
    ∃ (W : X.U_ab.toScheme.Opens) (hW : IsAffineOpen W)
      (φ₀ : Γ(X.U_ab.toScheme, W) ⟶ .of k) (_ : Spec.map φ₀ ≫ hW.fromSpec = x₀)
      (V : X.A_U.left.Opens) (z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V))
      (m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(X.U_ab.toScheme, W))
      (l₀ : Fin (Module.finrank ℚ F) → k),
      IsLieChart X.A_U hW.fromSpec V z m ∧
      Submodule.span k (Set.range fun a : 𝓞 F ↦ ((m a).map φ₀.hom)ᵀ *ᵥ l₀) = ⊤ := by
  classical
  obtain ⟨W, ⟨hW, V, z, m, b, v, hlie, hdet⟩, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp (landsIn_iff_mem.mp hx)
  obtain ⟨φ₀, hφ₀⟩ := landsIn_opensRange.mp (by rw [hW.opensRange_fromSpec]; exact landsIn_iff_mem.mpr hxW)
  obtain ⟨hm1, hm_add, hm_mul⟩ := ringHom_of_isLieChart (isLieChart_map hφ₀ hlie)
  let g := Module.finrank ℚ F; let m₀ (a : 𝓞 F) := (m a).map φ₀.hom; let v₀ := φ₀.hom ∘ v
  have hunit : IsUnit (Matrix.of fun row j ↦ (m₀ (b j) *ᵥ v₀) row).det := by
    have h1 : (Matrix.of fun row j ↦ (m₀ (b j) *ᵥ v₀) row) = (Matrix.of fun row j ↦ (m (b j) *ᵥ v) row).map φ₀.hom := by
      ext row j; simp [m₀, v₀, mulVec, dotProduct, map_sum]
    rw [h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdet.map φ₀.hom
  obtain ⟨toDual, htoDual_inj, htoDual_mul⟩ := exists_frobenius_dual_charP (F := F) (k := k) (p := p)
  let act := rmMatrixAlgHom m₀ hm1 hm_add hm_mul
  let ψ₀ : (k ⊗[ℤ] 𝓞 F) →ₗ[k] (Fin g → k) :=
    { toFun x := act x *ᵥ v₀, map_add' _ _ := by simp [map_add, add_mulVec], map_smul' _ _ := by simp [map_smul, smul_mulVec] }
  have : Nonempty (Fin g) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hψ₀_surj : Function.Surjective ψ₀ := by
    have hspan := (basisOfLinearIndependentOfCardEqFinrank
      (Matrix.linearIndependent_cols_of_det_ne_zero hunit.ne_zero) (by simp)).span_eq
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; refine ⟨1 ⊗ₜ[ℤ] b j, ?_⟩
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank, ψ₀] using
      congrArg (· *ᵥ v₀) (rmMatrixAlgHom_tmul m₀ hm1 hm_add hm_mul (b j))
  let ψ := LinearEquiv.ofBijective ψ₀
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis k b), Module.finrank_fin_fun, Fintype.card_fin])).mpr hψ₀_surj,
    hψ₀_surj⟩
  let l₀ : Fin g → k := fun j ↦ toDual 1 (ψ.symm (Pi.single j 1))
  have hl_dual (a : 𝓞 F) (w : Fin g → k) : w ⬝ᵥ (m₀ a)ᵀ *ᵥ l₀ = toDual (1 ⊗ₜ[ℤ] a) (ψ.symm w) := by
    have hm_ψ : ψ ((1 ⊗ₜ[ℤ] a) * ψ.symm w) = m₀ a *ᵥ w := by
      change act ((1 ⊗ₜ[ℤ] a) * ψ.symm w) *ᵥ v₀ = _
      rw [map_mul, rmMatrixAlgHom_tmul, ← Matrix.mulVec_mulVec]
      exact congrArg (m₀ a *ᵥ ·) (ψ.apply_symm_apply w)
    have hdot (u : Fin g → k) : u ⬝ᵥ l₀ = toDual 1 (ψ.symm u) := by
      conv_rhs => rw [← Finset.univ_sum_single u]
      simp only [map_sum, dotProduct, l₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Pi.single j (u j) = u j • Pi.single j 1 by ext l; by_cases h : l = j <;> simp [h],
        LinearEquiv.map_smul, LinearMap.map_smul, smul_eq_mul, mul_comm]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hdot (m₀ a *ᵥ w), ← hm_ψ, ψ.symm_apply_apply]
    simpa [mul_one] using (htoDual_mul (1 ⊗ₜ[ℤ] a) 1 (ψ.symm w)).symm
  have hli : LinearIndependent k (fun j ↦ (m₀ (b j))ᵀ *ᵥ l₀) := linearIndependent_iff'.mpr fun s c hc j hj ↦ by
    have hsum : ∑ j ∈ s, c j • (1 ⊗ₜ[ℤ] b j : k ⊗[ℤ] 𝓞 F) = 0 := by
      apply htoDual_inj; refine LinearMap.ext fun u ↦ ?_; obtain ⟨w, rfl⟩ := ψ.symm.surjective u
      simpa [dotProduct_sum, dotProduct_smul, hl_dual, map_sum, map_smul] using congrArg (w ⬝ᵥ ·) hc
    simp only [← Algebra.TensorProduct.basis_apply b] at hsum
    exact linearIndependent_iff'.mp (Algebra.TensorProduct.basis k b).linearIndependent s c hsum j hj
  have hspan : Submodule.span k (Set.range fun j ↦ (m₀ (b j))ᵀ *ᵥ l₀) = ⊤ := by
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).span_eq
  exact ⟨W, hW, φ₀, hφ₀, V, z, m, l₀, hlie, eq_top_iff.mpr fun w _ ↦
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨b j, rfl⟩) (hspan ▸ Submodule.mem_top)⟩

end

end Lib.HilbertModularForms.Geometry.Engine
