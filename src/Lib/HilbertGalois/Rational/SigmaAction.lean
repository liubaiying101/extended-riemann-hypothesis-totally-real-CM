module

public import Lib.HilbertGalois.Rational.LiftChar
public import Lib.HilbertModularForms.Analytic.Forms

/-!
# Galois involution `σ` on `ℍ²`, `GL₂(𝔸ᶠ)`, and `AdelicFn (realQuadField d)`

Defines `sigmaInfPlace`, `sigmaHalfSpace`, `sigmaAdele`, `sigmaGL2Adele`, `sigmaGL2`, and
`sigmaAction`, and proves that `sigmaAction d` is an involution preserving
`CuspFormsChar k (liftLevel d 𝔫) (liftChar d 𝔫 ψ)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Action of `quadGalAut d` on infinite places of `realQuadField d`. -/
def sigmaInfPlace (d : ℕ) (w : InfinitePlace (realQuadField d)) : InfinitePlace (realQuadField d) :=
  InfinitePlace.mk (w.embedding.comp (quadGalAut d).toRingHom)

/-- Galois involution `σ` on `HilbertHalfSpace (realQuadField d)`. -/
def sigmaHalfSpace (d : ℕ) (z : HilbertHalfSpace (realQuadField d)) :
    HilbertHalfSpace (realQuadField d) := fun w ↦ z (sigmaInfPlace d w)

/-- Galois involution `σ` on the finite adele ring `New.𝔸f (realQuadField d)`. -/
def sigmaAdele (d : ℕ) : New.𝔸f (realQuadField d) →+* New.𝔸f (realQuadField d) :=
  New.adeleMap (quadGalAut d).toRingHom

/-- Galois involution `σ` on `GL₂(𝔸ᶠ_{K_d})`. -/
def sigmaGL2Adele (d : ℕ) :
    GL (Fin 2) (New.𝔸f (realQuadField d)) →* GL (Fin 2) (New.𝔸f (realQuadField d)) :=
  Matrix.GeneralLinearGroup.map (sigmaAdele d)

/-- Galois involution `σ` on `GL₂(K_d)`. -/
def sigmaGL2 (d : ℕ) : GL (Fin 2) (realQuadField d) →* GL (Fin 2) (realQuadField d) :=
  Matrix.GeneralLinearGroup.map (quadGalAut d).toRingHom

/-- Linear action `(σ f)(z, g) = f(σ z, σ g)` on `AdelicFn (realQuadField d)`. -/
def sigmaAction (d : ℕ) : AdelicFn (realQuadField d) →ₗ[ℂ] AdelicFn (realQuadField d) where
  toFun f z g := f (sigmaHalfSpace d z) (sigmaGL2Adele d g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sigmaInfPlace_involutive {d : ℕ} (hd : d.Prime) (w : InfinitePlace (realQuadField d)) :
    sigmaInfPlace d (sigmaInfPlace d w) = w := by
  ext x
  dsimp only [sigmaInfPlace]
  simp only [NumberField.InfinitePlace.apply, RingHom.comp_apply]
  rw [NumberField.InfinitePlace.norm_embedding_eq, NumberField.InfinitePlace.apply,
    RingHom.comp_apply, NumberField.InfinitePlace.norm_embedding_eq]
  exact congrArg w (quadGalAut_sq hd x)

private theorem sigmaAdele_involutive {d : ℕ} (hd : d.Prime) (x : New.𝔸f (realQuadField d)) :
    sigmaAdele d (sigmaAdele d x) = x := by
  rw [sigmaAdele, New.adeleMap_adeleMap]
  have hcomp : (quadGalAut d).toRingHom.comp (quadGalAut d).toRingHom =
      RingHom.id (realQuadField d) := RingHom.ext (quadGalAut_sq hd)
  rw [hcomp, New.adeleMap_id]

private theorem sigmaGL2Adele_mem_K1 {d : ℕ} (𝔫 : (Ideal (𝓞 ℚ))⁰)
    {u : GL (Fin 2) (New.𝔸f (realQuadField d))} (hu : u ∈ K1 (liftLevel d 𝔫)) :
    sigmaGL2Adele d u ∈ K1 (liftLevel d 𝔫) := by
  let K := realQuadField d
  rw [K1, IsDedekindDomain.FiniteAdeleRing.mem_level1_iff] at hu ⊢
  obtain ⟨hg, hginv, hc, hd1⟩ := hu
  have had : ∀ x ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K,
      sigmaAdele d x ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K := fun x hx ↦ by
    rw [IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles] at hx ⊢
    intro w
    rw [sigmaAdele, New.adeleMap_apply (quadGalAut d).toRingHom rfl,
      HeightOneSpectrum.mem_adicCompletionIntegers, New.v_locMap_le_one_iff]
    exact hx _
  have hg' : ∀ i j, ((sigmaGL2Adele d u : GL (Fin 2) (New.𝔸f K)) :
      Matrix (Fin 2) (Fin 2) (New.𝔸f K)) i j ∈
      IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K := fun i j ↦ had _ (hg i j)
  have hginv' : ∀ i j, (↑(sigmaGL2Adele d u)⁻¹ : Matrix (Fin 2) (Fin 2) (New.𝔸f K)) i j ∈
      IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K := fun i j ↦ by
    rw [← map_inv]; exact had _ (hginv i j)
  have hcomp : ∀ x : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K,
      x ∈ IsDedekindDomain.FiniteAdeleRing.completedIdeal K (liftLevel d 𝔫).1 →
      (⟨sigmaAdele d x.1, had x.1 x.2⟩ : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 K) K) ∈
        IsDedekindDomain.FiniteAdeleRing.completedIdeal K (liftLevel d 𝔫).1 := by
    intro x hx
    rw [IsDedekindDomain.FiniteAdeleRing.completedIdeal_def, liftLevel_eq_span_absNorm,
      Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨r, hr⟩ := hx
    refine ⟨⟨sigmaAdele d r.1, had r.1 r.2⟩, Subtype.ext ?_⟩
    have hr' : (x : New.𝔸f K) = (Ideal.absNorm 𝔫.1 : New.𝔸f K) * (r : New.𝔸f K) := by
      simpa using congrArg Subtype.val hr
    simp only [Subalgebra.coe_mul, map_natCast, hr', map_mul]; norm_cast
  refine ⟨hg', hginv', hcomp _ hc, ?_⟩
  convert hcomp _ hd1 using 1
  ext; simp [sigmaGL2Adele, Matrix.GeneralLinearGroup.map_apply]

/-- `sigmaAction d` preserves `CuspFormsChar k 𝔫_d (ψ ∘ N)`. -/
theorem sigmaAction_mem_cuspFormsChar {d k : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {f : AdelicFn (realQuadField d)}
    (hf : f ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ)) :
    sigmaAction d f ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ) := by
  let K := realQuadField d
  let σ := quadGalAut d
  let 𝔪d := narrowRayModulus (liftLevel d 𝔫)
  let 𝔪 := narrowRayModulus 𝔫
  have haut : sigmaAction d f ∈ automorphicSubmodule (k : ℤ) := by
    rw [mem_automorphicSubmodule_iff]
    intro γ hγ g; ext z
    let γ' := sigmaGL2 d γ
    have hγ' : γ' ∈ GL2Plus K := by
      rw [mem_GL2Plus_iff] at hγ ⊢
      have hdet : (γ'.det : K) = σ (γ.det : K) := by
        change (σ.toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) K)).det = σ (γ.det : K)
        rw [← RingHom.map_det]; rfl
      rw [hdet]; exact hγ.map σ.toRingHom
    have hemb : ∀ w : InfinitePlace K,
        realEmb (sigmaInfPlace d w) = (realEmb w).comp σ.toRingHom := fun w ↦ by
      have hreal : (sigmaInfPlace d w).embedding = w.embedding.comp σ.toRingHom := by
        rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (sigmaInfPlace d w)) with h | h
        · exact h
        · have hconj : ComplexEmbedding.conjugate (sigmaInfPlace d w).embedding =
              (sigmaInfPlace d w).embedding :=
            InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal (sigmaInfPlace d w))
          rwa [hconj] at h
      refine RingHom.ext fun x ↦ Complex.ofReal_injective ?_
      simp [realEmb, InfinitePlace.embedding_of_isReal_apply, hreal]
    have htoGL : ∀ w : InfinitePlace K, toGLReal (sigmaInfPlace d w) γ = toGLReal w γ' := fun w ↦ by
      ext i j; simp [toGLReal, γ', sigmaGL2, hemb w]; rfl
    have hsmul : sigmaHalfSpace d (γ • z) = γ' • sigmaHalfSpace d z := by
      ext w
      change ((γ • z) (sigmaInfPlace d w) : ℂ) = ((γ' • sigmaHalfSpace d z) w : ℂ)
      simp [HilbertModularForms.smul_apply, sigmaHalfSpace, htoGL w]
    have hfactor : automorphyFactor (k : ℤ) γ z =
        automorphyFactor (k : ℤ) γ' (sigmaHalfSpace d z) := by
      simp only [automorphyFactor, detNormFactor]
      have hnorm : Algebra.norm ℚ (γ'.det : K) = Algebra.norm ℚ (γ.det : K) := by
        have hdet : (γ'.det : K) = σ (γ.det : K) := by
          change (σ.toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) K)).det = σ (γ.det : K)
          rw [← RingHom.map_det]; rfl
        rw [hdet, Algebra.norm_eq_of_algEquiv σ]
      rw [hnorm]; congr 1; symm
      refine Fintype.prod_bijective (sigmaInfPlace d)
        ⟨fun w₁ w₂ h ↦ by simpa [sigmaInfPlace_involutive hd] using congrArg (sigmaInfPlace d) h,
         fun w ↦ ⟨sigmaInfPlace d w, sigmaInfPlace_involutive hd w⟩⟩ _ _ fun w ↦ ?_
      simp [htoGL w, sigmaHalfSpace]
    have hdiag : sigmaGL2Adele d (diagEmb γ * g) = diagEmb γ' * sigmaGL2Adele d g := by
      rw [map_mul]; congr 1; ext i j
      simp [sigmaGL2Adele, sigmaAdele, diagEmb, γ', sigmaGL2, Matrix.GeneralLinearGroup.map_apply]
    have hf_aut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1.1 γ' hγ' (sigmaGL2Adele d g))
      (sigmaHalfSpace d z)
    change automorphyFactor (k : ℤ) γ z *
        f (sigmaHalfSpace d (γ • z)) (sigmaGL2Adele d (diagEmb γ * g)) =
      f (sigmaHalfSpace d z) (sigmaGL2Adele d g)
    rw [hfactor, hsmul, hdiag]; exact hf_aut
  have hinv : sigmaAction d f ∈ invariantSubmodule (K1 (liftLevel d 𝔫)) := by
    rw [mem_invariantSubmodule_iff]; intro u hu z g
    change f (sigmaHalfSpace d z) (sigmaGL2Adele d (g * u)) = f (sigmaHalfSpace d z) (sigmaGL2Adele d g)
    rw [map_mul]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.1.2 _ (sigmaGL2Adele_mem_K1 𝔫 hu) _ _
  have hhol : sigmaAction d f ∈ holomorphicSubmodule := fun g ↦ by
    have hP_diff : Differentiable ℂ (fun z : InfinitePlace K → ℂ ↦ fun w ↦ z (sigmaInfPlace d w)) :=
      differentiable_pi.mpr fun w ↦ differentiable_apply (sigmaInfPlace d w)
    have hP_maps : Set.MapsTo (fun z : InfinitePlace K → ℂ ↦ fun w ↦ z (sigmaInfPlace d w))
        (halfSpaceSet K) (halfSpaceSet K) := fun z hz w ↦ hz (sigmaInfPlace d w)
    exact (hf.1.1.1.2 (sigmaGL2Adele d g)).comp hP_diff.differentiableOn hP_maps
  have h_tendsto : Filter.Tendsto (sigmaHalfSpace d) atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]; intro w
    exact (Filter.tendsto_pi.mp (Filter.tendsto_comap : Filter.Tendsto (fun z : HilbertHalfSpace K ↦
      fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) (sigmaInfPlace d w)
  have hbdd : sigmaAction d f ∈ boundedAtCuspsSubmodule := fun g ↦
    (hf.1.1.2 (sigmaGL2Adele d g)).comp_tendsto h_tendsto
  have hzero : sigmaAction d f ∈ zeroAtCuspsSubmodule := fun g ↦
    (hf.2 (sigmaGL2Adele d g)).comp h_tendsto
  have hdiam : sigmaAction d f ∈ ⨅ 𝔞 : idealsPrimeTo 𝔪d,
      LinearMap.ker (diamond (liftLevel d 𝔫) 𝔞 -
        ((liftChar d 𝔫 ψ) (rayClassMk 𝔪d 𝔞) : ℂ) • LinearMap.id) := by
    rw [Submodule.mem_iInf]; intro 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    let y : (New.𝔸f K)ˣ := Units.map (sigmaAdele d).toMonoidHom (primeToIdele (liftLevel d 𝔫) 𝔞)
    have hy_ord : ∀ w : HeightOneSpectrum (𝓞 K),
        IsDedekindDomain.FiniteAdeleRing.adicOrd y w =
          IsDedekindDomain.FiniteAdeleRing.adicOrd (primeToIdele (liftLevel d 𝔫) 𝔞)
            (New.FinPlace.comap σ.toRingHom w) := fun w ↦ by
      rw [IsDedekindDomain.FiniteAdeleRing.adicOrd_def, IsDedekindDomain.FiniteAdeleRing.adicOrd_def]
      change -WithZero.log (Valued.v (sigmaAdele d (primeToIdele (liftLevel d 𝔫) 𝔞 : New.𝔸f K) w)) = _
      rw [sigmaAdele, New.adeleMap_apply σ.toRingHom rfl,
        New.v_locMap_eq_of_surjective σ.toRingHom rfl σ.surjective]
    let eO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    have hcomap_dvd : ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣ (liftLevel d 𝔫).1 → (New.FinPlace.comap σ.toRingHom v).asIdeal ∣ (liftLevel d 𝔫).1 := by
      intro v hv
      rw [liftLevel_eq_span_absNorm, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff] at hv ⊢
      change ((Ideal.absNorm 𝔫.1 : ℕ) : 𝓞 K) ∈ Ideal.comap eO.toRingHom v.asIdeal
      rw [Ideal.mem_comap]; convert hv using 1; simp [map_natCast]
    have hcomap_sq : ∀ w : HeightOneSpectrum (𝓞 K),
        New.FinPlace.comap σ.toRingHom (New.FinPlace.comap σ.toRingHom w) = w := fun w ↦ by
      refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
      change eO (eO x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
      rw [show eO (eO x) = x from Subtype.ext (quadGalAut_sq hd x.1)]
    have hcomap_bij : Function.Bijective (New.FinPlace.comap σ.toRingHom) :=
      ⟨fun w₁ w₂ h ↦ by
        have h' := congrArg (New.FinPlace.comap σ.toRingHom) h; rwa [hcomap_sq, hcomap_sq] at h',
       fun w ↦ ⟨New.FinPlace.comap σ.toRingHom w, hcomap_sq w⟩⟩
    let σFrac : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
      { toFun := fun I ↦ ∏ᶠ w : HeightOneSpectrum (𝓞 K),
          w.unitOfPrime K ^ FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom w)
            (I : FractionalIdeal (𝓞 K)⁰ K)
        map_one' := by simp [FractionalIdeal.count_one]
        map_mul' := fun I J ↦ by
          have hfin : ∀ L : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
              (Function.mulSupport fun w : HeightOneSpectrum (𝓞 K) ↦
                w.unitOfPrime K ^ FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom w)
                  (L : FractionalIdeal (𝓞 K)⁰ K)).Finite := fun L ↦
            ((FractionalIdeal.finite_factors (L : FractionalIdeal (𝓞 K)⁰ K)).preimage
              hcomap_bij.injective.injOn).subset fun w hw h0 ↦ hw (by dsimp only at h0 ⊢; rw [h0, zpow_zero])
          simp only [Units.val_mul, FractionalIdeal.count_mul K _ (Units.ne_zero I) (Units.ne_zero J),
            zpow_add]
          exact finprod_mul_distrib (hfin I) (hfin J) }
    have hσFrac_count : ∀ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (w : HeightOneSpectrum (𝓞 K)),
        FractionalIdeal.count K w (σFrac I : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom w) (I : FractionalIdeal (𝓞 K)⁰ K) := by
      intro I w
      have hfin_supp : ∀ᶠ u : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom u) (I : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
        rw [Filter.eventually_cofinite]
        exact (FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 K)⁰ K)).preimage
          hcomap_bij.injective.injOn
      have hsup : (Function.mulSupport fun u : HeightOneSpectrum (𝓞 K) ↦
          u.unitOfPrime K ^ FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom u)
            (I : FractionalIdeal (𝓞 K)⁰ K)).Finite :=
        (Filter.eventually_cofinite.mp hfin_supp).subset fun u hu h0 ↦
          hu (by dsimp only at h0 ⊢; rw [h0, zpow_zero])
      have hval : (σFrac I : FractionalIdeal (𝓞 K)⁰ K) = ∏ᶠ u : HeightOneSpectrum (𝓞 K),
          (u.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
            FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom u)
              (I : FractionalIdeal (𝓞 K)⁰ K) := by
        change Units.coeHom (FractionalIdeal (𝓞 K)⁰ K) (∏ᶠ u : HeightOneSpectrum (𝓞 K),
          u.unitOfPrime K ^ FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom u)
            (I : FractionalIdeal (𝓞 K)⁰ K)) = _
        rw [MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) hsup]
        exact finprod_congr fun u ↦ by simp [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
      rw [hval, FractionalIdeal.count_finprod K w _ hfin_supp]
    let σIdeals : idealsPrimeTo 𝔪d →* idealsPrimeTo 𝔪d :=
      { toFun := fun I ↦ ⟨σFrac I.1, by
          rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro w hw
          rw [hσFrac_count]
          exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp I.2 _
            ((Modulus.mem_support_iff 𝔪d _).mpr (hcomap_dvd w ((Modulus.mem_support_iff 𝔪d w).mp hw)))⟩
        map_one' := Subtype.ext (map_one σFrac)
        map_mul' := fun I J ↦ Subtype.ext (map_mul σFrac I.1 J.1) }
    have hσIdeals_coe : ∀ I : idealsPrimeTo 𝔪d,
        ((σIdeals I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          (σFrac I.1 : FractionalIdeal (𝓞 K)⁰ K) := fun _ ↦ rfl
    have hy_eq : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y = (σIdeals 𝔞).1 := by
      apply Units.ext
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
          (Units.ne_zero (IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y)),
        ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero (σIdeals 𝔞).1)]
      refine finprod_congr fun w ↦ congrArg ((w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ·) ?_
      rw [IsDedekindDomain.FiniteAdeleRing.count_coe_toFractionalIdeal, hy_ord,
        ← IsDedekindDomain.FiniteAdeleRing.count_coe_toFractionalIdeal,
        toFractionalIdeal_primeToIdele, hσIdeals_coe, hσFrac_count]
    let 𝔞' : idealsPrimeTo 𝔪d := σIdeals 𝔞
    have hy_eq' : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y =
        (𝔞' : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := hy_eq
    have hy1 : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ (liftLevel d 𝔫).1 → (y : New.𝔸f K) v = 1 := by
      intro v hv
      change sigmaAdele d (primeToIdele (liftLevel d 𝔫) 𝔞 : New.𝔸f K) v = 1
      rw [sigmaAdele, New.adeleMap_apply σ.toRingHom rfl,
        primeToIdele_apply_eq_one (liftLevel d 𝔫) 𝔞 (hcomap_dvd v hv), map_one]
    have hnorm_hom : (normRayClassMap d 𝔫).comp ((rayClassMk 𝔪d).comp σIdeals) =
        (normRayClassMap d 𝔫).comp (rayClassMk 𝔪d) := by
      refine TauCeti.NumberFieldArithmetic.idealsAway_hom_ext fun J v hv hJv ↦ ?_
      have hv_ndvd : ¬ v.asIdeal ∣ 𝔪d.finitePart := fun h ↦ hv ((Modulus.mem_support_iff 𝔪d v).mpr h)
      have hv_mem := prime_mem_integralIdealsPrimeTo_of_not_dvd hv_ndvd
      have hw0_ndvd : ¬ (New.FinPlace.comap σ.toRingHom v).asIdeal ∣ 𝔪d.finitePart := fun h ↦ by
        have h' := hcomap_dvd _ h; rw [hcomap_sq] at h'; exact hv_ndvd h'
      have hw0_mem := prime_mem_integralIdealsPrimeTo_of_not_dvd hw0_ndvd
      have hJ_eq : rayClassMk 𝔪d J = idealClass 𝔪d ⟨v.asIdeal, hv_mem⟩ := by
        rw [idealClass_apply]; congr 1; apply Subtype.ext; apply Units.ext
        simpa [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom] using hJv
      have hσJ_eq : rayClassMk 𝔪d (σIdeals J) =
          idealClass 𝔪d ⟨(New.FinPlace.comap σ.toRingHom v).asIdeal, hw0_mem⟩ := by
        rw [idealClass_apply]; congr 1; apply Subtype.ext; apply Units.ext
        rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero (σIdeals J).1),
          ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
            (Units.ne_zero (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪d.support
              ⟨(New.FinPlace.comap σ.toRingHom v).asIdeal, hw0_mem⟩ : (FractionalIdeal (𝓞 K)⁰ K)ˣ))]
        refine finprod_congr fun u ↦ congrArg ((u.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ·) ?_
        rw [hσIdeals_coe, hσFrac_count, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
        change FractionalIdeal.count K (New.FinPlace.comap σ.toRingHom u) (J.1 : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.count K u ((New.FinPlace.comap σ.toRingHom v).asIdeal : FractionalIdeal (𝓞 K)⁰ K)
        rw [hJv]
        by_cases hu : u = New.FinPlace.comap σ.toRingHom v
        · subst hu; rw [hcomap_sq, FractionalIdeal.count_self, FractionalIdeal.count_self]
        · have hcu : New.FinPlace.comap σ.toRingHom u ≠ v := fun h ↦ hu (by rw [← h, hcomap_sq])
          rw [FractionalIdeal.count_maximal_coprime K _ hcu.symm,
            FractionalIdeal.count_maximal_coprime K _ (Ne.symm hu)]
      have hmap_eq : Ideal.map eO.toRingHom (New.FinPlace.comap σ.toRingHom v).asIdeal = v.asIdeal := by
        ext x
        rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨eO x, ?_, Subtype.ext (quadGalAut_sq hd x.1)⟩⟩
        change eO (eO x) ∈ v.asIdeal
        rwa [show eO (eO x) = x from Subtype.ext (quadGalAut_sq hd x.1)]
      have hN_eq : Ideal.absNorm (New.FinPlace.comap σ.toRingHom v).asIdeal = Ideal.absNorm v.asIdeal := by
        have habs_card : ∀ A : Ideal (𝓞 K), A ≠ ⊥ → Ideal.absNorm A = Nat.card (𝓞 K ⧸ A) :=
          fun A hA ↦ by rw [← Submodule.cardQuot_apply]; simp [Ideal.absNorm, hA]
        rw [habs_card _ (New.FinPlace.comap σ.toRingHom v).ne_bot, habs_card _ v.ne_bot]
        exact Nat.card_congr (Ideal.quotientEquiv _ v.asIdeal eO hmap_eq.symm).toEquiv
      have hNw0 := absNorm_mem_integralIdealsPrimeTo d 𝔫 hw0_mem
      have hNv := absNorm_mem_integralIdealsPrimeTo d 𝔫 hv_mem
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, hσJ_eq, hJ_eq]
      dsimp only [𝔪d, 𝔪]
      rw [normRayClassMap_idealClass d 𝔫 _ hw0_mem hNw0, normRayClassMap_idealClass d 𝔫 _ hv_mem hNv]
      congr 1; apply Subtype.ext
      change Ideal.span {(Ideal.absNorm (New.FinPlace.comap σ.toRingHom v).asIdeal : 𝓞 ℚ)} =
        Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 ℚ)}
      rw [hN_eq]
    have hchar_eq : liftChar d 𝔫 ψ (rayClassMk 𝔪d 𝔞') = liftChar d 𝔫 ψ (rayClassMk 𝔪d 𝔞) := by
      have := DFunLike.congr_fun hnorm_hom 𝔞
      simpa only [liftChar, MonoidHom.comp_apply] using congrArg (ψ ·) this
    have hscal : sigmaGL2Adele d (scalarGL (primeToIdele (liftLevel d 𝔫) 𝔞)) = scalarGL y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaGL2Adele, scalarGL, y]
    ext z g
    change f (sigmaHalfSpace d z) (sigmaGL2Adele d (g * scalarGL (primeToIdele (liftLevel d 𝔫) 𝔞))) =
      ((liftChar d 𝔫 ψ (rayClassMk 𝔪d 𝔞) : ℂ) * f (sigmaHalfSpace d z) (sigmaGL2Adele d g))
    rw [map_mul, hscal]
    have h1 := congrFun (congrFun (diamond_eq_rightTranslate_scalarGL 𝔞' hy_eq' hy1 hf.1.1)
      (sigmaHalfSpace d z)) (sigmaGL2Adele d g)
    have h2 := (Submodule.mem_iInf _).mp hf.1.2 𝔞'
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at h2
    have h2' := congrFun (congrFun h2 (sigmaHalfSpace d z)) (sigmaGL2Adele d g)
    change rightTranslate (scalarGL y) f (sigmaHalfSpace d z) (sigmaGL2Adele d g) = _
    rw [h1, h2', hchar_eq]; rfl
  exact ⟨⟨⟨⟨⟨haut, hinv⟩, hhol⟩, hbdd⟩, hdiam⟩, hzero⟩

/-- `sigmaAction d` is an involution when `d` is prime. -/
theorem sigmaAction_involutive {d : ℕ} (hd : d.Prime) (f : AdelicFn (realQuadField d)) :
    sigmaAction d (sigmaAction d f) = f := by
  ext z g
  change f (fun w ↦ z (sigmaInfPlace d (sigmaInfPlace d w))) (sigmaGL2Adele d (sigmaGL2Adele d g)) =
    f z g
  have hz : (fun w ↦ z (sigmaInfPlace d (sigmaInfPlace d w))) = z :=
    funext fun w ↦ by rw [sigmaInfPlace_involutive hd w]
  have hg : sigmaGL2Adele d (sigmaGL2Adele d g) = g := by
    ext i j; simp [sigmaGL2Adele, Matrix.GeneralLinearGroup.map_apply, sigmaAdele_involutive hd]
  rw [hz, hg]

end Lib.HilbertGalois.Rational
