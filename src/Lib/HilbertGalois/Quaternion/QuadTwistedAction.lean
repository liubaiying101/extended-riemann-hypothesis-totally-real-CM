module

public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators
import Lib.HilbertGalois.Quaternion.SplitQuadExtension

/-!
# Preservation of `CuspFormsChar` and Hecke intertwining under `quadSigmaAction`

Proves `quadSigmaAction_mem_cuspFormsChar` and `quadSigmaAction_heckeT` on top of
`QuadTwistedActionBase` and `SplitQuadExtension.quadNormRayClassMap_idealClass`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- `quadSigmaAction F d` preserves `CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 ψ)`. -/
theorem quadSigmaAction_mem_cuspFormsChar [NumberField.IsTotallyReal F]
    {d k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {f : AdelicFn (quadExtField F d)}
    (hf : f ∈ CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 ψ)) :
    quadSigmaAction F d f ∈
      CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 ψ) := by
  let _ := hd; let F₀ := quadExtField F d; let σ := quadExtGalAut F d
  let 𝔪₀ := narrowRayModulus (quadExtLevel F d 𝔫); let 𝔪 := narrowRayModulus 𝔫
  have haut : quadSigmaAction F d f ∈ automorphicSubmodule (k : ℤ) := by
    rw [mem_automorphicSubmodule_iff]; intro γ hγ g; ext z
    let γ' := quadSigmaGL2 F d γ
    have hγ' : γ' ∈ GL2Plus F₀ := by
      rw [mem_GL2Plus_iff] at hγ ⊢
      have hdet : (γ'.det : F₀) = σ (γ.det : F₀) := by
        change (σ.toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) F₀)).det = σ (γ.det : F₀)
        rw [← RingHom.map_det]; rfl
      rw [hdet]; exact hγ.map σ.toRingHom
    have hemb (w : InfinitePlace F₀) :
        realEmb (quadSigmaInfPlace F d w) = (realEmb w).comp σ.toRingHom := by
      have hreal : (quadSigmaInfPlace F d w).embedding = w.embedding.comp σ.toRingHom := by
        rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (quadSigmaInfPlace F d w)) with h | h
        · exact h
        · have hconj : ComplexEmbedding.conjugate (quadSigmaInfPlace F d w).embedding =
              (quadSigmaInfPlace F d w).embedding :=
            InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal (quadSigmaInfPlace F d w))
          rwa [hconj] at h
      refine RingHom.ext fun x ↦ Complex.ofReal_injective ?_
      simp [realEmb, InfinitePlace.embedding_of_isReal_apply, hreal]
    have htoGL (w : InfinitePlace F₀) : toGLReal (quadSigmaInfPlace F d w) γ = toGLReal w γ' := by
      ext i j; simp [toGLReal, γ', quadSigmaGL2, hemb w]; rfl
    have hsmul : quadSigmaHalfSpace F d (γ • z) = γ' • quadSigmaHalfSpace F d z := by
      ext w; change ((γ • z) (quadSigmaInfPlace F d w) : ℂ) = ((γ' • quadSigmaHalfSpace F d z) w : ℂ)
      simp [HilbertModularForms.smul_apply, quadSigmaHalfSpace, htoGL w]
    have hfactor : automorphyFactor (k : ℤ) γ z =
        automorphyFactor (k : ℤ) γ' (quadSigmaHalfSpace F d z) := by
      simp only [automorphyFactor, detNormFactor]
      have hnorm : Algebra.norm ℚ (γ'.det : F₀) = Algebra.norm ℚ (γ.det : F₀) := by
        have hdet : (γ'.det : F₀) = σ (γ.det : F₀) := by
          change (σ.toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) F₀)).det = σ (γ.det : F₀)
          rw [← RingHom.map_det]; rfl
        rw [hdet]; exact Algebra.norm_eq_of_algEquiv (σ.restrictScalars ℚ) _
      rw [hnorm]; congr 1; symm
      refine Fintype.prod_bijective (quadSigmaInfPlace F d)
        ⟨fun w₁ w₂ h ↦ by simpa [quadSigmaInfPlace_involutive F hσ] using congrArg (quadSigmaInfPlace F d) h,
         fun w ↦ ⟨quadSigmaInfPlace F d w, quadSigmaInfPlace_involutive F hσ w⟩⟩ _ _ fun w ↦ ?_
      simp [htoGL w, quadSigmaHalfSpace]
    have hdiag : quadSigmaGL2Adele F d (diagEmb γ * g) = diagEmb γ' * quadSigmaGL2Adele F d g := by
      rw [map_mul]; congr 1; ext i j
      simp [quadSigmaGL2Adele, quadSigmaAdele, diagEmb, γ', quadSigmaGL2, Matrix.GeneralLinearGroup.map_apply]
    have hf_aut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1.1 γ' hγ' (quadSigmaGL2Adele F d g))
      (quadSigmaHalfSpace F d z)
    change automorphyFactor (k : ℤ) γ z *
        f (quadSigmaHalfSpace F d (γ • z)) (quadSigmaGL2Adele F d (diagEmb γ * g)) =
      f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d g)
    rw [hfactor, hsmul, hdiag]; exact hf_aut
  have hinv : quadSigmaAction F d f ∈ invariantSubmodule (K1 (quadExtLevel F d 𝔫)) := by
    rw [mem_invariantSubmodule_iff]; intro u hu z g
    change f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d (g * u)) =
      f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d g)
    rw [map_mul]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.1.2 _ (quadSigmaGL2Adele_mem_K1 F 𝔫 hu) _ _
  have hhol : quadSigmaAction F d f ∈ holomorphicSubmodule := fun g ↦
    (hf.1.1.1.2 (quadSigmaGL2Adele F d g)).comp
      (differentiable_pi.mpr fun w ↦ differentiable_apply (quadSigmaInfPlace F d w)).differentiableOn
      fun _ hz w ↦ hz (quadSigmaInfPlace F d w)
  have h_tendsto : Filter.Tendsto (quadSigmaHalfSpace F d) atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]; intro w
    exact (Filter.tendsto_pi.mp (Filter.tendsto_comap : Filter.Tendsto (fun z : HilbertHalfSpace F₀ ↦
      fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) (quadSigmaInfPlace F d w)
  have hbdd : quadSigmaAction F d f ∈ boundedAtCuspsSubmodule := fun g ↦
    (hf.1.1.2 (quadSigmaGL2Adele F d g)).comp_tendsto h_tendsto
  have hzero : quadSigmaAction F d f ∈ zeroAtCuspsSubmodule := fun g ↦
    (hf.2 (quadSigmaGL2Adele F d g)).comp h_tendsto
  have hdiam : quadSigmaAction F d f ∈ ⨅ 𝔞 : idealsPrimeTo 𝔪₀,
      LinearMap.ker (diamond (quadExtLevel F d 𝔫) 𝔞 -
        ((quadExtChar F d 𝔫 ψ) (rayClassMk 𝔪₀ 𝔞) : ℂ) • LinearMap.id) := by
    rw [Submodule.mem_iInf]; intro 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    let y : (New.𝔸f F₀)ˣ := Units.map (quadSigmaAdele F d).toMonoidHom (primeToIdele (quadExtLevel F d 𝔫) 𝔞)
    have hy_ord (w : HeightOneSpectrum (𝓞 F₀)) :
        adicOrd y w = adicOrd (primeToIdele (quadExtLevel F d 𝔫) 𝔞) (New.FinPlace.comap σ.toRingHom w) := by
      rw [adicOrd_def, adicOrd_def]
      change -WithZero.log (Valued.v (quadSigmaAdele F d (primeToIdele (quadExtLevel F d 𝔫) 𝔞 : New.𝔸f F₀) w)) = _
      rw [quadSigmaAdele, New.adeleMap_apply σ.toRingHom rfl,
        New.v_locMap_eq_of_surjective σ.toRingHom rfl σ.surjective]
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    have hcomap_bij : Function.Bijective (New.FinPlace.comap σ.toRingHom) :=
      ⟨fun w₁ w₂ h ↦ by
        have h' := congrArg (New.FinPlace.comap σ.toRingHom) h
        rwa [comap_quadExtGalAut_sq F hσ, comap_quadExtGalAut_sq F hσ] at h',
       fun w ↦ ⟨New.FinPlace.comap σ.toRingHom w, comap_quadExtGalAut_sq F hσ w⟩⟩
    let σFrac : (FractionalIdeal (𝓞 F₀)⁰ F₀)ˣ →* (FractionalIdeal (𝓞 F₀)⁰ F₀)ˣ :=
      { toFun := fun I ↦ ∏ᶠ w, w.unitOfPrime F₀ ^
          FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom w) (I : FractionalIdeal (𝓞 F₀)⁰ F₀)
        map_one' := by simp [FractionalIdeal.count_one]
        map_mul' := fun I J ↦ by
          have hfin (L : (FractionalIdeal (𝓞 F₀)⁰ F₀)ˣ) : (Function.mulSupport fun w ↦
              w.unitOfPrime F₀ ^ FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom w)
                (L : FractionalIdeal (𝓞 F₀)⁰ F₀)).Finite :=
            ((FractionalIdeal.finite_factors (L : FractionalIdeal (𝓞 F₀)⁰ F₀)).preimage
              hcomap_bij.injective.injOn).subset fun w hw h0 ↦ hw (by dsimp only at hw ⊢; rw [h0, zpow_zero])
          simp only [Units.val_mul, FractionalIdeal.count_mul F₀ _ (Units.ne_zero I) (Units.ne_zero J), zpow_add]
          exact finprod_mul_distrib (hfin I) (hfin J) }
    have hσFrac_count (I : (FractionalIdeal (𝓞 F₀)⁰ F₀)ˣ) (w : HeightOneSpectrum (𝓞 F₀)) :
        FractionalIdeal.count F₀ w (σFrac I : FractionalIdeal (𝓞 F₀)⁰ F₀) =
          FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom w) (I : FractionalIdeal (𝓞 F₀)⁰ F₀) := by
      have hfin_supp : ∀ᶠ u in Filter.cofinite,
          FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom u) (I : FractionalIdeal (𝓞 F₀)⁰ F₀) = 0 :=
        Filter.eventually_cofinite.mpr ((FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 F₀)⁰ F₀)).preimage
          hcomap_bij.injective.injOn)
      have hsup : (Function.mulSupport fun u ↦ u.unitOfPrime F₀ ^ FractionalIdeal.count F₀
          (New.FinPlace.comap σ.toRingHom u) (I : FractionalIdeal (𝓞 F₀)⁰ F₀)).Finite :=
        (Filter.eventually_cofinite.mp hfin_supp).subset fun u hu h0 ↦
          hu (by dsimp only at hu ⊢; rw [h0, zpow_zero])
      have hval : (σFrac I : FractionalIdeal (𝓞 F₀)⁰ F₀) = ∏ᶠ u, (u.asIdeal : FractionalIdeal (𝓞 F₀)⁰ F₀) ^
          FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom u) (I : FractionalIdeal (𝓞 F₀)⁰ F₀) := by
        change Units.coeHom (FractionalIdeal (𝓞 F₀)⁰ F₀) (σFrac I) = _
        rw [show σFrac I = ∏ᶠ u, u.unitOfPrime F₀ ^ FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom u)
          (I : FractionalIdeal (𝓞 F₀)⁰ F₀) from rfl,
          MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 F₀)⁰ F₀)) hsup]
        exact finprod_congr fun u ↦ by simp [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
      rw [hval, FractionalIdeal.count_finprod F₀ w _ hfin_supp]
    let σIdeals : idealsPrimeTo 𝔪₀ →* idealsPrimeTo 𝔪₀ :=
      { toFun := fun I ↦ ⟨σFrac I.1, by
          rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro w hw; rw [hσFrac_count]
          exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp I.2 _ ((Modulus.mem_support_iff 𝔪₀ _).mpr
            (comap_quadExtGalAut_dvd F 𝔫 w ((Modulus.mem_support_iff 𝔪₀ w).mp hw)))⟩
        map_one' := Subtype.ext (map_one σFrac)
        map_mul' := fun I J ↦ Subtype.ext (map_mul σFrac I.1 J.1) }
    have hy_eq : toFractionalIdeal y = (σIdeals 𝔞).1 := by
      apply Units.ext
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F₀ (Units.ne_zero (toFractionalIdeal y)),
        ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F₀ (Units.ne_zero (σIdeals 𝔞).1)]
      refine finprod_congr fun w ↦ congrArg ((w.asIdeal : FractionalIdeal (𝓞 F₀)⁰ F₀) ^ ·) ?_
      rw [count_coe_toFractionalIdeal, hy_ord, ← count_coe_toFractionalIdeal,
        toFractionalIdeal_primeToIdele]; exact (hσFrac_count 𝔞.1 w).symm
    have hy1 (v : HeightOneSpectrum (𝓞 F₀)) (hv : v.asIdeal ∣ (quadExtLevel F d 𝔫).1) : (y : New.𝔸f F₀) v = 1 := by
      change quadSigmaAdele F d (primeToIdele (quadExtLevel F d 𝔫) 𝔞 : New.𝔸f F₀) v = 1
      rw [quadSigmaAdele, New.adeleMap_apply σ.toRingHom rfl,
        primeToIdele_apply_eq_one (quadExtLevel F d 𝔫) 𝔞 (comap_quadExtGalAut_dvd F 𝔫 v hv), map_one]
    have hnorm_hom : (quadNormRayClassMap F d 𝔫).comp ((rayClassMk 𝔪₀).comp σIdeals) =
        (quadNormRayClassMap F d 𝔫).comp (rayClassMk 𝔪₀) := by
      refine TauCeti.NumberFieldArithmetic.idealsAway_hom_ext fun J v hv hJv ↦ ?_
      have hv_ndvd : ¬ v.asIdeal ∣ 𝔪₀.finitePart := fun h ↦ hv ((Modulus.mem_support_iff 𝔪₀ v).mpr h)
      have hw0_ndvd : ¬ (New.FinPlace.comap σ.toRingHom v).asIdeal ∣ 𝔪₀.finitePart := fun h ↦ by
        have h' := comap_quadExtGalAut_dvd F 𝔫 _ h; rw [comap_quadExtGalAut_sq F hσ] at h'; exact hv_ndvd h'
      have hprime_mem (u : HeightOneSpectrum (𝓞 F₀)) (hu : ¬ u.asIdeal ∣ 𝔪₀.finitePart) :
          u.asIdeal ∈ integralIdealsPrimeTo 𝔪₀ := by
        rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
        refine ⟨u.ne_bot, by by_contra hne; exact hu (Ideal.dvd_iff_le.mpr
          (le_sup_right.trans (u.isMaximal.eq_of_le hne le_sup_left).ge))⟩
      have hv_mem := hprime_mem v hv_ndvd
      have hw0_mem := hprime_mem (New.FinPlace.comap σ.toRingHom v) hw0_ndvd
      have hJ_eq : rayClassMk 𝔪₀ J = idealClass 𝔪₀ ⟨v.asIdeal, hv_mem⟩ := by
        rw [idealClass_apply]; congr 1; apply Subtype.ext; apply Units.ext
        simpa [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom] using hJv
      have hσJ_eq : rayClassMk 𝔪₀ (σIdeals J) =
          idealClass 𝔪₀ ⟨(New.FinPlace.comap σ.toRingHom v).asIdeal, hw0_mem⟩ := by
        rw [idealClass_apply]; congr 1; apply Subtype.ext; apply Units.ext
        rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F₀ (Units.ne_zero (σIdeals J).1),
          ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F₀
            (Units.ne_zero (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support
              ⟨(New.FinPlace.comap σ.toRingHom v).asIdeal, hw0_mem⟩ : (FractionalIdeal (𝓞 F₀)⁰ F₀)ˣ))]
        refine finprod_congr fun u ↦ congrArg ((u.asIdeal : FractionalIdeal (𝓞 F₀)⁰ F₀) ^ ·) ?_
        change FractionalIdeal.count F₀ u (σFrac J.1 : FractionalIdeal (𝓞 F₀)⁰ F₀) = _
        rw [hσFrac_count, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
        change FractionalIdeal.count F₀ (New.FinPlace.comap σ.toRingHom u) (J.1 : FractionalIdeal (𝓞 F₀)⁰ F₀) =
          FractionalIdeal.count F₀ u ((New.FinPlace.comap σ.toRingHom v).asIdeal : FractionalIdeal (𝓞 F₀)⁰ F₀)
        rw [hJv]; by_cases hu : u = New.FinPlace.comap σ.toRingHom v
        · subst hu; rw [comap_quadExtGalAut_sq F hσ, FractionalIdeal.count_self, FractionalIdeal.count_self]
        · have hcu : New.FinPlace.comap σ.toRingHom u ≠ v := fun h ↦ hu (by rw [← h, comap_quadExtGalAut_sq F hσ])
          rw [FractionalIdeal.count_maximal_coprime F₀ _ hcu.symm, FractionalIdeal.count_maximal_coprime F₀ _ (Ne.symm hu)]
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, hσJ_eq, hJ_eq]
      dsimp only [𝔪₀, 𝔪]
      rw [quadNormRayClassMap_idealClass F hd h2 𝔫 _ hw0_mem (relNorm_prime_mem F 𝔫 _ hw0_ndvd),
        quadNormRayClassMap_idealClass F hd h2 𝔫 _ hv_mem (relNorm_prime_mem F 𝔫 _ hv_ndvd)]
      congr 1; apply Subtype.ext
      let eOF : 𝓞 F₀ ≃ₐ[𝓞 F] 𝓞 F₀ :=
        { eO with commutes' := fun a ↦ Subtype.ext (by
            change σ (algebraMap F F₀ (a : F)) = algebraMap F F₀ (a : F); exact σ.commutes (a : F)) }
      exact Ideal.relNorm_comap_algEquiv (R := 𝓞 F) eOF v.asIdeal
    have hchar_eq : quadExtChar F d 𝔫 ψ (rayClassMk 𝔪₀ (σIdeals 𝔞)) =
        quadExtChar F d 𝔫 ψ (rayClassMk 𝔪₀ 𝔞) := by
      have := DFunLike.congr_fun hnorm_hom 𝔞
      simpa only [quadExtChar, MonoidHom.comp_apply] using congrArg (ψ ·) this
    have hscal : quadSigmaGL2Adele F d (scalarGL (primeToIdele (quadExtLevel F d 𝔫) 𝔞)) = scalarGL y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2Adele, scalarGL, y]
    ext z g
    change f (quadSigmaHalfSpace F d z)
        (quadSigmaGL2Adele F d (g * scalarGL (primeToIdele (quadExtLevel F d 𝔫) 𝔞))) =
      ((quadExtChar F d 𝔫 ψ (rayClassMk 𝔪₀ 𝔞) : ℂ) *
        f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d g))
    rw [map_mul, hscal]
    have h1 := congrFun (congrFun (diamond_eq_rightTranslate_scalarGL (σIdeals 𝔞) hy_eq hy1 hf.1.1)
      (quadSigmaHalfSpace F d z)) (quadSigmaGL2Adele F d g)
    have h2' := (Submodule.mem_iInf _).mp hf.1.2 (σIdeals 𝔞)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h2'
    have h2'' := congrFun (congrFun h2' (quadSigmaHalfSpace F d z)) (quadSigmaGL2Adele F d g)
    change rightTranslate (scalarGL y) f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d g) = _
    rw [h1, h2'', hchar_eq]; rfl
  exact ⟨⟨⟨⟨⟨haut, hinv⟩, hhol⟩, hbdd⟩, hdiam⟩, hzero⟩

/-- `quadSigmaAction F d` intertwines `heckeT` at `w` with `heckeT` at `σ(w)`. -/
theorem quadSigmaAction_heckeT {d : ℕ} (k : ℤ) (hd : d.Prime)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (w : New.FinPlace (quadExtField F d))
    {f : AdelicFn (quadExtField F d)} (hf : f ∈ invariantSubmodule (K1 (quadExtLevel F d 𝔫))) :
    quadSigmaAction F d (heckeT k (quadExtLevel F d 𝔫) (primeIdeal0 w) f) =
      heckeT k (quadExtLevel F d 𝔫)
        (primeIdeal0 (New.FinPlace.comap (quadExtGalAut F d).toRingHom w))
        (quadSigmaAction F d f) := by
  let _ := hd; let σ := quadExtGalAut F d; let w' := New.FinPlace.comap σ.toRingHom w
  let g := diagGL (idealIdele (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w))) 1
  let g' := diagGL (idealIdele (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w'))) 1
  have := finite_decompQuotient_K1 (quadExtLevel F d 𝔫) g
  have := finite_decompQuotient_K1 (quadExtLevel F d 𝔫) (quadSigmaGL2Adele F d g)
  have := finite_decompQuotient_K1 (quadExtLevel F d 𝔫) g'
  let : Fintype (DoubleCoset.DecompQuotient (K1 (quadExtLevel F d 𝔫)) (K1 (quadExtLevel F d 𝔫)) g) :=
    Fintype.ofFinite _
  have hinv_apply (φ : AdelicFn (quadExtField F d)) (hφ : φ ∈ invariantSubmodule (K1 (quadExtLevel F d 𝔫)))
      {u : GL (Fin 2) (New.𝔸f (quadExtField F d))} (hu : u ∈ K1 (quadExtLevel F d 𝔫)) z x :
      φ z (x * u) = φ z x := by
    have h := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hφ u) hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
    exact congrFun (congrFun h z) x
  have hσ_inv_sub : quadSigmaAction F d f ∈ invariantSubmodule (K1 (quadExtLevel F d 𝔫)) :=
    (Submodule.mem_iInf _).mpr fun u ↦ (Submodule.mem_iInf _).mpr fun hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; ext z x
      change f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d (x * u)) =
        f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d x)
      rw [map_mul]; exact hinv_apply f hf (quadSigmaGL2Adele_mem_K1 F 𝔫 hu) _ _
  have hσ_rt (h : GL (Fin 2) (New.𝔸f (quadExtField F d))) (φ : AdelicFn (quadExtField F d)) :
      quadSigmaAction F d (rightTranslate h φ) = rightTranslate (quadSigmaGL2Adele F d h) (quadSigmaAction F d φ) := by
    ext z x
    change φ (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d x * h) =
      φ (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d (x * quadSigmaGL2Adele F d h))
    rw [map_mul, quadSigmaGL2Adele_involutive F hσ]
  have hK1_iff (u : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
      quadSigmaGL2Adele F d u ∈ K1 (quadExtLevel F d 𝔫) ↔ u ∈ K1 (quadExtLevel F d 𝔫) :=
    ⟨fun h ↦ by simpa [quadSigmaGL2Adele_involutive F hσ u] using quadSigmaGL2Adele_mem_K1 F 𝔫 h,
     quadSigmaGL2Adele_mem_K1 F 𝔫⟩
  have hhecke_σ : quadSigmaAction F d (heckeOperator g (K1 (quadExtLevel F d 𝔫)) f) =
      heckeOperator (quadSigmaGL2Adele F d g) (K1 (quadExtLevel F d 𝔫)) (quadSigmaAction F d f) := by
    rw [heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]; simp_rw [hσ_rt]; symm
    refine heckeOperator_eq_sum_of_leftCosets
      (fun v : DoubleCoset.DecompQuotient (K1 (quadExtLevel F d 𝔫)) (K1 (quadExtLevel F d 𝔫)) g ↦
        quadSigmaGL2Adele F d ((v.out : GL (Fin 2) (New.𝔸f (quadExtField F d))) * g))
      (fun v ↦ DoubleCoset.mem_doubleCoset.mpr ⟨quadSigmaGL2Adele F d v.out,
        quadSigmaGL2Adele_mem_K1 F 𝔫 v.out.2, 1, (K1 (quadExtLevel F d 𝔫)).one_mem, by simp [map_mul]⟩)
      (fun x hx ↦ by
        obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
        have hσx : quadSigmaGL2Adele F d (k₁ * quadSigmaGL2Adele F d g * k₂) ∈
            DoubleCoset.doubleCoset g (K1 (quadExtLevel F d 𝔫) : Set (GL (Fin 2) (New.𝔸f (quadExtField F d))))
              (K1 (quadExtLevel F d 𝔫)) :=
          DoubleCoset.mem_doubleCoset.mpr ⟨quadSigmaGL2Adele F d k₁, quadSigmaGL2Adele_mem_K1 F 𝔫 hk₁,
            quadSigmaGL2Adele F d k₂, quadSigmaGL2Adele_mem_K1 F 𝔫 hk₂,
            by simp [map_mul, quadSigmaGL2Adele_involutive F hσ]⟩
        obtain ⟨k₁', hk₁', k₂', hk₂', hk_eq⟩ := DoubleCoset.mem_doubleCoset.mp hσx
        let v : DoubleCoset.DecompQuotient (K1 (quadExtLevel F d 𝔫)) (K1 (quadExtLevel F d 𝔫)) g :=
          QuotientGroup.mk ⟨k₁', hk₁'⟩
        obtain ⟨n, hn⟩ := open scoped Pointwise in QuotientGroup.mk_out_eq_mul
          ((ConjAct.toConjAct g • K1 (quadExtLevel F d 𝔫)).subgroupOf (K1 (quadExtLevel F d 𝔫))) ⟨k₁', hk₁'⟩
        have hn' : g⁻¹ * (n : GL (Fin 2) (New.𝔸f (quadExtField F d))) * g ∈ K1 (quadExtLevel F d 𝔫) :=
          DoubleCoset.conj_mem_of_stabilizer g n
        have hout : (v.out : GL (Fin 2) (New.𝔸f (quadExtField F d))) = k₁' * n := by
          simpa [v, Subgroup.coe_mul] using congrArg Subtype.val hn
        refine ⟨v, QuotientGroup.eq.mpr ?_⟩
        rw [← hK1_iff, map_mul, map_inv, quadSigmaGL2Adele_involutive F hσ, hk_eq, hout,
          show (k₁' * (n : GL (Fin 2) (New.𝔸f (quadExtField F d))) * g)⁻¹ * (k₁' * g * k₂') =
            (g⁻¹ * (n : GL (Fin 2) (New.𝔸f (quadExtField F d))) * g)⁻¹ * k₂' by group]
        exact (K1 (quadExtLevel F d 𝔫)).mul_mem ((K1 (quadExtLevel F d 𝔫)).inv_mem hn') hk₂')
      (fun v₁ v₂ h ↦ by
        rw [QuotientGroup.eq, ← hK1_iff, map_mul, map_inv, quadSigmaGL2Adele_involutive F hσ,
          quadSigmaGL2Adele_involutive F hσ] at h
        exact DoubleCoset.mk_out_mul_injective (K1 (quadExtLevel F d 𝔫)) (K1 (quadExtLevel F d 𝔫)) g
          (QuotientGroup.eq.mpr h))
      hσ_inv_sub
  let y : (New.𝔸f (quadExtField F d))ˣ := Units.map (quadSigmaAdele F d).toMonoidHom
    (idealIdele (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w)))
  have hσg_eq : quadSigmaGL2Adele F d g = diagGL y 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2Adele, g, diagGL, TauCeti.diagGL_apply, y]
  have hy_frac : toFractionalIdeal y =
      toFractionalIdeal (idealIdele (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w'))) := by
    rw [toFractionalIdeal_idealIdele]; apply Units.ext
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (quadExtField F d)
        (Units.ne_zero (toFractionalIdeal y)),
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (quadExtField F d)
        (Units.ne_zero (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w') :
          (FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d))ˣ))]
    refine finprod_congr fun u ↦ congrArg
      ((u.asIdeal : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) ^ ·) ?_
    rw [count_coe_toFractionalIdeal, adicOrd_def]
    change -WithZero.log (Valued.v (quadSigmaAdele F d
      (idealIdele (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w)) : New.𝔸f (quadExtField F d)) u)) = _
    rw [quadSigmaAdele, New.adeleMap_apply σ.toRingHom rfl,
      New.v_locMap_eq_of_surjective σ.toRingHom rfl σ.surjective, ← adicOrd_def,
      ← count_coe_toFractionalIdeal, toFractionalIdeal_idealIdele, FractionalIdeal.coe_mk0,
      FractionalIdeal.coe_mk0]
    by_cases hu : u = w'
    · subst hu; rw [show New.FinPlace.comap σ.toRingHom w' = w from comap_quadExtGalAut_sq F hσ w,
        show (primeIdeal0 w).1 = w.asIdeal from rfl, show (primeIdeal0 w').1 = w'.asIdeal from rfl,
        FractionalIdeal.count_self, FractionalIdeal.count_self]
    · have hcu : New.FinPlace.comap σ.toRingHom u ≠ w := fun h ↦ hu (by rw [← comap_quadExtGalAut_sq F hσ u, h])
      rw [show (primeIdeal0 w).1 = w.asIdeal from rfl, show (primeIdeal0 w').1 = w'.asIdeal from rfl,
        FractionalIdeal.count_maximal_coprime (quadExtField F d) _ hcu.symm,
        FractionalIdeal.count_maximal_coprime (quadExtField F d) _ (Ne.symm hu)]
  let u := (idealIdele (FractionalIdeal.mk0 (quadExtField F d) (primeIdeal0 w')))⁻¹ * y
  obtain ⟨hu1, hu2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp <|
    show u ∈ integralUnits (𝓞 (quadExtField F d)) (quadExtField F d) by
      rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy_frac, inv_mul_cancel]
  have hdiag_mem : diagGL u 1 ∈ K1 (quadExtLevel F d 𝔫) := mem_level1_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, hu1, zero_mem, one_mem],
     fun i j ↦ by
       rw [show (diagGL u 1)⁻¹ = diagGL u⁻¹ 1 from inv_eq_of_mul_eq_one_left (by
         ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two])]
       fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, hu2, zero_mem, one_mem],
     by convert (completedIdeal (quadExtField F d) (quadExtLevel F d 𝔫).1).zero_mem
        apply Subtype.ext; simp [diagGL, TauCeti.diagGL_apply],
     by convert (completedIdeal (quadExtField F d) (quadExtLevel F d 𝔫).1).zero_mem
        apply Subtype.ext; simp [diagGL, TauCeti.diagGL_apply]⟩
  have hdc_eq : heckeOperator (quadSigmaGL2Adele F d g) (K1 (quadExtLevel F d 𝔫)) (quadSigmaAction F d f) =
      heckeOperator g' (K1 (quadExtLevel F d 𝔫)) (quadSigmaAction F d f) :=
    heckeOperator_eq_of_mem_doubleCoset (DoubleCoset.mem_doubleCoset.mpr
      ⟨1, (K1 (quadExtLevel F d 𝔫)).one_mem, diagGL u 1, hdiag_mem, by
        rw [hσg_eq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [g', diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two, u]⟩) hσ_inv_sub
  have hnorm_eq : heckeNormFactor k (primeIdeal0 w) = heckeNormFactor k (primeIdeal0 w') := by
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    have hmap : Ideal.map eO.toRingHom w'.asIdeal = w.asIdeal := by
      ext x; rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨eO x, by
        change eO (eO x) ∈ w.asIdeal
        rwa [show eO (eO x) = x from RingOfIntegers.coe_injective (quadExtGalAut_sq F hσ x.1)],
        RingOfIntegers.coe_injective (quadExtGalAut_sq F hσ x.1)⟩⟩
    have hc (A : Ideal (𝓞 (quadExtField F d))) (hA : A ≠ ⊥) :
        Ideal.absNorm A = Nat.card (𝓞 (quadExtField F d) ⧸ A) := by
      rw [← Submodule.cardQuot_apply]; simp [Ideal.absNorm, hA]
    have habs : Ideal.absNorm (primeIdeal0 w).1 = Ideal.absNorm (primeIdeal0 w').1 := by
      rw [show (primeIdeal0 w).1 = w.asIdeal from rfl, show (primeIdeal0 w').1 = w'.asIdeal from rfl,
        hc _ w.ne_bot, hc _ w'.ne_bot]
      exact Nat.card_congr (Ideal.quotientEquiv _ w.asIdeal eO hmap.symm).toEquiv.symm
    simp only [heckeNormFactor, habs]
  rw [heckeT, heckeT, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hhecke_σ, hdc_eq, hnorm_eq]

end Lib.HilbertGalois
