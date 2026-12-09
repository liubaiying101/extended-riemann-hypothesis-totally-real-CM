module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCore
public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux
public import Lib.HilbertGalois.Carayol.CarayolWoodsHoleBridgeAux1
import Lib.HilbertGalois.Carayol.CarayolConcreteCurve
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolWoodsHoleBridgeAux2
import Lib.HilbertGalois.Carayol.CarayolWoodsHoleBridgeAux3
import Lib.PadicComparison.Primitive.ComparisonTheorem
import TauCeti.FieldTheory.IsSepClosed

/-!
# Geometric covers to Kuga–Sato Woods Hole trace identity

Packages the geometric cover data into `CarayolGeomCoverBundle` and proves
`carayolKugaSatoWoodsHoleProp_of_geomCover`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GeomCoverBundle

/-- **Geometric cover bundle** packaging Milestone B + C deliverables for Kuga–Sato `A^ν` at level
`K' = carayolProIwahoriLevel w₁ φ₁ K₀`: integral good-reduction datum `G` over `Spec R`, per-good-place
`CarayolSimilSplitCoverData` with pairwise commuting correspondence operators, and word-level
`CarayolKugaSatoGaloisInput` + `CarayolOrbitCover`. -/
structure CarayolGeomCoverBundle (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (φ_K : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    [Algebra (cmCompositum F d) ℂ]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ : Subgroup (carayolSimilAdelic D d))
    (w : QuatWeight F) (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (a_T a_S : New.FinPlace F → ℂ)
    (Good_E : Set (New.FinPlace (cmCompositum F d))) where
  R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)
  [isNoethR : IsNoetherianRing R]
  G : CarayolGoodReductionDatum F (cmCompositum F d) R
  hR_w0 : ∀ A : New.ClosurePlace, New.IsPlaceOver A (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) →
    ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A
  hR_good : ∀ wE ∈ Good_E,
    ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
      ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A
  cover : ∀ wE ∈ Good_E,
    CarayolSimilSplitCoverDataAt (F := F) R
      (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (cmCompositum F d) (wE.below F)
  hcover_wE : ∀ wE hwE, (cover wE hwE).wE = wE
  hcomm_cover : ∀ (n : Fin (2 * (kugaSatoExp w * carayolAbelianDim F + 1) + 1))
    {wE₁ : New.FinPlace (cmCompositum F d)} (hwE₁ : wE₁ ∈ Good_E)
    {wE₂ : New.FinPlace (cmCompositum F d)} (hwE₂ : wE₂ ∈ Good_E)
    (T₁ S₁ T₂ S₂ : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
        (.op (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))))),
    IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1
      (cover wE₁ hwE₁).π₁ (cover wE₁ hwE₁).uT T₁ →
    IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1
      (cover wE₁ hwE₁).π₁ (cover wE₁ hwE₁).uS S₁ →
    IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1
      (cover wE₂ hwE₂).π₁ (cover wE₂ hwE₂).uT T₂ →
    IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1
      (cover wE₂ hwE₂).π₁ (cover wE₂ hwE₂).uS S₂ →
    Commute T₁ T₂ ∧ Commute T₁ S₂ ∧ Commute S₁ T₂ ∧ Commute S₁ S₂
  wordCover : ∀ {σ : Type}
    (gen : σ → CarayolIntSplitGen D K (w₁.below F) d χ_base.val.1 a_T a_S),
    (∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).gen.w.below F),
      carayolSplitUnitElem (gen s).gen.w (gen s).gen.hstar
        (Units.map (gen s).gen.φ_v.symm.toMonoidHom M) ∈ K₀) →
    ∀ (h_good : ∀ s, (gen s).gen.w ∈ Good_E)
      (h_split : ∀ s, D.IsSplitAtFinPlace ((gen s).gen.w.below F))
      (_h_phi : ∀ s, (gen s).gen.φ_v = φ_K ((gen s).gen.w.below F) (h_split s))
      (_h_b : ∀ s, ∃ (hchi_s : New.chiK d (gen s).p = 1)
        (hpE_s : ((gen s).p : 𝓞 (cmCompositum F d)) ∈ (gen s).gen.w.asIdeal),
        (gen s).b = (exists_carayol_split_root_at_place (F := F) (d := d) (gen s).hp hchi_s hpE_s).choose)
      {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
      (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A),
      (∀ (n : Fin (2 * (kugaSatoExp w * carayolAbelianDim F + 1) + 1)) (s : σ),
        ((gen s).gen.isT = true →
          IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1
            (cover (gen s).gen.w (h_good s)).π₁ (cover (gen s).gen.w (h_good s)).uT (eig.T n s)) ∧
        ((gen s).gen.isT = false →
          IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1
            (cover (gen s).gen.w (h_good s)).π₁ (cover (gen s).gen.w (h_good s)).uS (eig.T n s))) →
      ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ) {ι_b : Type}
        (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
        (_hh_b_int : ∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d)
        (N_glob : ℕ) (_hN : 0 < N_glob)
        (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)),
        let h_pk := fun q : { i : ι_b // i ∈ I_b } × Σ L : { L : List σ // L ∈ S_words }, CarayolIntWordIdx gen L.1 ↦
          h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2
        ∃ (I : CarayolKugaSatoGaloisInput G (kugaSatoExp w) eig S_words c_w)
          (hI₀ : I.I₀ = ({ i : ι_b // i ∈ I_b } × Σ L : { L : List σ // L ∈ S_words }, CarayolIntWordIdx gen L.1))
          (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
            UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
            (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
            (kugaSatoExp w))
          (_hfin : Finite (C.K' ⧸ C.N.subgroupOf C.K'))
          (𝒪' : D.QuatOrder) (α_pel : (carayolAlg D (cmCompositum F d))ˣ)
          (Q : Finset ℕ) (b : ℕ → ℤ),
          C.K' = carayolProIwahoriLevel w₁ φ₁ K₀ ∧
          (∀ γ, C.ι γ = carayolSimilRatPosToAdelic γ) ∧
          (∀ γ z, C.act γ z = carayolSimilActUHP τ₀ hindef.1 γ z) ∧
          (∀ γ z v, C.ρ γ z v = carayolCanonRightMul hindef hindef.1 d γ z v) ∧
          (∀ g z, C.Λ g z = (carayolCanonPeriodLattice hindef 𝒪' d α_pel Q b g z).toAddSubgroup) ∧
          (∀ a, (C.pt a).down ≫ I.c_leg = C.dat a) ∧
          (∀ q a, (C.pt a).down ≫ I.u q = C.dat (a.1, a.2.1 * h_pk (hI₀ ▸ q),
            fun i ↦ carayolCMActionLin τ₀ d a.1 (2 * (N_glob : 𝓞 (cmCompositum F d)) ^ 2 * α i)
              (a.2.2 i))) ∧
          (∀ q ∈ I.β.support, ∀ n ∈ C.N,
            (h_pk (hI₀ ▸ q))⁻¹ * n * h_pk (hI₀ ▸ q) ∈ carayolProIwahoriLevel w₁ φ₁ K₀) ∧
          (∀ q, I.β q = a_b (hI₀ ▸ q).1.1 * c_w (hI₀ ▸ q).2.1.1) ∧
          (∀ g (z₀ : UpperHalfPlane) m₀,
            New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀)) ∧
          (∀ g (z₀ : UpperHalfPlane) m₀, New.IsHolomorphicImmersionAt
            (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀))

attribute [instance] CarayolGeomCoverBundle.isNoethR

end GeomCoverBundle

section WoodsHoleBridge

/-- **Woods Hole ↔ CM Bridge**: discharges `CarayolKugaSatoWoodsHoleProp` (up to `hχ_sheet` at
`wE ∈ Good_E`) from `CarayolGPrimeTraceInterfaceEWP` and `CarayolGeomCoverBundle`. -/
theorem carayolKugaSatoWoodsHoleProp_of_geomCover
    (h_tr : CarayolGPrimeTraceInterfaceEWP)
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F)
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (hindef : D.IsIndefiniteCurveQuat τ₀)
    (_hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    (w : QuatWeight F) (k : ℕ) (_hk : 2 ≤ k) (hw2 : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hpar : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hKo : IsOpen (K : Set D.QuatAdelic)) (_hKle : K ≤ D.adelicOrderUnits 𝒪)
    (S_K : Finset (New.FinPlace F))
    (φ_K : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (hKmax : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S_K →
      IsMaximalCompactAt D K v (φ_K v hv))
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (_hchi : New.chiK d ℓ = 1)
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁ : IsMaximalCompactAt D K (w₁.below F) φ₁)
    (f_D : IndefQuatFn D τ₀ w) (hf : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf0 : f_D ≠ 0)
    (ω_D : New.AlgHeckeChar F)
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g,
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D z g)
    (a_T a_S : New.FinPlace F → ℂ)
    (haT : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D)
    (haS : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → ∀ z g,
      f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hχ_cm : ∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hχ_conj : ∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (hχ_ω : ∀ a : (New.𝔸f F)ˣ,
      χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) =
        ω_D.val.1 a)
    (hext : carayolSimilExtend f_D χ_base.val.1 ≠ 0)
    (K₀ : Subgroup (carayolSimilAdelic D d))
    (hK₀o : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hK₀_neat : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_iw : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
        carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (hK₀_fac : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      χ_base.val.1 e_u = 1 ∧ q_u ∈ carayolDualLevel D K ω_D.val.1 ∧
      Valued.v (e_u.val w₁ - 1) < 1)
    (_S_most : Finset (New.FinPlace F)) (Good_E : Set (New.FinPlace (cmCompositum F d)))
    (hGood_props : ∀ wE ∈ Good_E,
      D.IsSplitAtFinPlace (wE.below F) ∧ wE.below F ∉ S_K ∧ wE.below F ≠ w₁.below F ∧
      (hK₀_neat.p_neat : 𝓞 F) ∉ (wE.below F).asIdeal ∧ star wE ≠ wE ∧
      wE.q = (wE.below F).q ∧ HasSiblingPlace (wE.below F) ∧
      New.chiK d (wE.below F).q.minFac = 1 ∧
      New.CharUnramifiedAt χ_base.val.1 (star wE) ∧
      New.CharUnramifiedAt
        (carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)).val.1 wE)
    (hχ_sheet : ∀ wE ∈ Good_E, ∀ (p f : ℕ) (_hp : p.Prime) (b : ℤ),
      (wE.below F).q = p ^ f →
      (p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) →
      IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) →
      carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal →
      ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b, New.CharUnramifiedAt χ_base.val.1 w')
    (hK₀_split : ∀ wE ∈ Good_E, ∃ (hstar : star wE ≠ wE)
      (φ_v : D.atFinPlace (wE.below F) ≃ₐ[New.LocField (wE.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (wE.below F))),
      IsMaximalCompactAt D K (wE.below F) φ_v ∧
      ∀ M ∈ New.localIntGL (Fin 2) (wE.below F),
        carayolSplitUnitElem wE hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀)
    (_hu₀_S : New.inducedPrime (p := ℓ) τ₀.embedding ∉ S_K)
    (_hu₀_split : D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (_hu₀_sib : HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (_hu₀_w1 : New.inducedPrime (p := ℓ) τ₀.embedding ≠ w₁.below F)
    (_hu₀_p : (hK₀_neat.p_neat : 𝓞 F) ∉ (New.inducedPrime (p := ℓ) τ₀.embedding).asIdeal)
    (hwk_τ₀ : w.k τ₀ = k)
    (bundle : letI : Algebra (cmCompositum F d) ℂ := (cmEmbAt F d τ₀).toAlgebra
      CarayolGeomCoverBundle ℓ F D τ₀ hindef 𝒪 K φ_K d w₁ φ₁ K₀ w χ_base a_T a_S Good_E) :
    ∃ (ρ : New.Period.PadicRep Gal(New.Ω / cmCompositum F d) ℓ)
      (ε : New.Ω →+* PadicAlgCl ℓ),
      Continuous ρ.rep ∧
      New.GaloisRep.IsGoodAt ρ.rep ((New.intQpBar ℓ).comap ε) ∧
      New.GaloisRep.JumpsRelAt ρ.rep ((New.intQpBar ℓ).comap ε) New.GaloisRep.OccursIn
        (fun σ ↦ if σ = New.ιℓ.symm.toRingHom.comp
            (ε.comp (algebraMap (cmCompositum F d) New.Ω))
          then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) ∧
      (∀ wE ∈ Good_E, ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
        let η_E := carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)
        let lam_e : ℂ := ((η_E.val.1 (New.locIdele wE (New.uniformizer wE)))⁻¹ : ℂˣ)
        New.GaloisRep.IsGoodAt ρ.rep A ∧
        ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
          New.GaloisRep.PolyKillsAt ρ.rep A s
            (carayolHeckePoly (wE.below F).q (New.ιℓ (lam_e * a_T (wE.below F)))
              (New.ιℓ (lam_e ^ 2 * a_S (wE.below F))))) ∧
      (∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
        New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u →
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          w.k τ = k ∧ w.detPow τ = 0) →
        ∀ wE ∈ Good_E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
          New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn
              (fun σ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0)) := by
  let instAlg : Algebra (cmCompositum F d) ℂ := (cmEmbAt F d τ₀).toAlgebra
  let E := cmCompositum F d
  let R := bundle.R
  let G := bundle.G
  let ν := kugaSatoExp w
  let dY := ν * carayolAbelianDim F + 1
  let Y := G.toUniversalData.toIntegralCurve.kugaSato ν
  obtain ⟨hsmoothY, hpropY, hchR_Y, hchΩ_Y⟩ := carayol_kugaSato_smoothOfRelativeDimension_and_charted G ν
  let σ : Type := { wE // wE ∈ Good_E } × Bool
  let mkGen (s : σ) : CarayolIntSplitGen D K (w₁.below F) d χ_base.val.1 a_T a_S :=
    let wE := s.1.1
    have hwE := s.1.2
    have hgp := hGood_props wE hwE
    let hp_ex := (wE.below F).asIdeal.exists_prime_and_absNorm_eq_pow
    let p := hp_ex.choose
    let f := hp_ex.choose_spec.choose
    have hp_memF : (p : 𝓞 F) ∈ (wE.below F).asIdeal := hp_ex.choose_spec.choose_spec.2.1
    have hp : p.Prime := hp_ex.choose_spec.choose_spec.2.2.1
    have hqf : (wE.below F).q = p ^ f := hp_ex.choose_spec.choose_spec.2.2.2
    have hchi_p : New.chiK d p = 1 := by
      rw [← carayol_minFac_eq_of_mem hp hp_memF]; exact hgp.2.2.2.2.2.2.2.1
    have hp_memE : (p : 𝓞 E) ∈ wE.asIdeal := by simpa [New.FinPlace.mem_comap] using hp_memF
    let hb := exists_carayol_split_root_at_place (F := F) (d := d) hp hchi_p hp_memE
    { gen :=
        { w := wE, hstar := hgp.2.2.2.2.1, hne_v₁ := hgp.2.2.1
          φ_v := φ_K (wE.below F) hgp.1, hmax := hKmax (wE.below F) hgp.1 hgp.2.1
          hunr := hgp.2.2.2.2.2.2.2.2.1, isT := s.2 }
      p := p, f := f, hp := hp, hq := hqf, b := hb.choose
      hdvd := hb.choose_spec.1, hcop := hb.choose_spec.2.1, hmem := hb.choose_spec.2.2 }
  have hgen_K₀ : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((mkGen s).gen.w.below F),
      carayolSplitUnitElem (mkGen s).gen.w (mkGen s).gen.hstar
        (Units.map (mkGen s).gen.φ_v.symm.toMonoidHom M) ∈ K₀ := by
    intro s M hM
    obtain ⟨hstar, φ_v, hmax_v, hK₀_v⟩ := hK₀_split s.1.1 s.1.2
    obtain ⟨M₀, rfl⟩ := hM
    let v := s.1.1.below F
    have hgp := hGood_props s.1.1 s.1.2
    let x : (D.atFinPlace v)ˣ :=
      Units.map (φ_K v hgp.1).symm.toMonoidHom (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M₀)
    have hqK : D.singleQuatUnit v x ∈ K := (hKmax v hgp.1 hgp.2.1).1 M₀
    have hM' : Units.map φ_v.toMonoidHom (D.evalAt v (D.singleQuatUnit v x)) ∈ New.localIntGL (Fin 2) v :=
      hmax_v.2 _ hqK
    have hev : D.evalAt v (D.singleQuatUnit v x) = x := Units.ext <|
      QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
        (by change New.singleAdele v x.val.imI v = x.val.imI; simp)
        (by change New.singleAdele v x.val.imJ v = x.val.imJ; simp)
        (by change New.singleAdele v x.val.imK v = x.val.imK; simp)
    have hx_eq : Units.map φ_v.symm.toMonoidHom
        (Units.map φ_v.toMonoidHom (D.evalAt v (D.singleQuatUnit v x))) = x := by
      rw [hev]; apply Units.ext; exact φ_v.symm_apply_apply x.val
    have hmem := hK₀_v _ hM'
    rw [hx_eq] at hmem
    exact hmem
  choose T_w S_w hT_corr hS_corr _ _ using fun (n : Fin (2 * dY + 1)) (wE : { wE // wE ∈ Good_E }) ↦
    let cov := bundle.cover wE.1 wE.2
    carayol_kugaSato_eichler_shimura_away_and_at_ell (F := F) (E := E) (ℓ := ℓ) (d := dY)
      cov.π₁ cov.uT cov.uS cov.hG cov.hinvT cov.hinvS n.1
  let T_op : ∀ n : Fin (2 * dY + 1), σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y)) :=
    fun n s ↦ if s.2 then T_w n s.1 else S_w n s.1
  have hT_gal : ∀ n s (g : Gal(New.Ω / E)), Commute (T_op n s)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω / E) Y n.1 g) := fun n ⟨wE, b⟩ g ↦ by
    let cov := bundle.cover wE.1 wE.2
    have h_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) cov.hG n.1
    cases b
    · exact isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω / E) n.1
        cov.π₁ cov.uS h_inj (hS_corr n wE) g
    · exact isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω / E) n.1
        cov.π₁ cov.uT h_inj (hT_corr n wE) g
  have hTT : ∀ n s t, Commute (T_op n s) (T_op n t) := fun n ⟨wE₁, b₁⟩ ⟨wE₂, b₂⟩ ↦ by
    have hc := bundle.hcomm_cover n wE₁.2 wE₂.2
      (T_w n wE₁) (S_w n wE₁) (T_w n wE₂) (S_w n wE₂)
      (hT_corr n wE₁) (hS_corr n wE₁) (hT_corr n wE₂) (hS_corr n wE₂)
    cases b₁ <;> cases b₂
    · exact hc.2.2.2
    · exact hc.2.2.1
    · exact hc.2.1
    · exact hc.1
  obtain ⟨N, r, Fmap, h_eig, hr_cont⟩ := New.Variety.exists_isEigenQuotient
    (ρ := fun n : Fin (2 * dY + 1) ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ)
      (CommRingCat.of R) New.Ω Gal(New.Ω / E) Y n.1)
    (T := T_op) (New.ιℓ ∘ (carayolIntGenEig w ∘ mkGen)) hT_gal
    (fun n x _ l ↦ New.Variety.ellAdicCohom.continuous_galoisAction n.1 E x l)
  obtain ⟨ε, hε_emb, hε_over⟩ :=
    carayol_exists_closure_embedding_at_cmEmbAt (F := F) (ℓ := ℓ) (d := d) τ₀
  have hR_ε : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈
      (New.intQpBar ℓ).comap ε :=
    bundle.hR_w0 _ hε_over
  have hℓ_w₀ : (ℓ : 𝓞 E) ∈ (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)).asIdeal :=
    New.natCast_mem_placeOfEmb (New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀))
  have h_good₀ : New.GaloisRep.IsGoodAt r ((New.intQpBar ℓ).comap ε) :=
    carayol_isGoodAt_of_eigenQuotient_at_ell Fin.val h_eig hℓ_w₀ hε_over hR_ε
  have h_jumps_at {A : New.ClosurePlace}
      (hRA : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) :
      New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
        (fun σ' ↦ if σ' = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) := by
    have hj := carayol_kugaSato_jumpsRelAt_of_gPrimeTraceEWP h_tr hdeg hsplit hindef hw2 hw3 hpar
      𝒪 hKo hw₁ hφ₁ hf hf0 hω hχ_cm hχ_conj hχ_ω hext hK₀o hK₀_neat hK₀_iw hK₀_fac haT haS
      mkGen hgen_K₀ A T_op hT_gal hTT hRA r Fmap h_eig fun eig heig_T S_words c_w _ I_b a_b h_b
        hh_b_int N_glob hN α ↦
      bundle.wordCover mkGen hgen_K₀ (fun s ↦ s.1.2) (fun s ↦ (hGood_props s.1.1 s.1.2).1)
        (fun _ ↦ rfl)
        (fun s ↦ ⟨by
            dsimp only [mkGen]
            have hgp := hGood_props s.1.1 s.1.2
            have hp_ex := (s.1.1.below F).asIdeal.exists_prime_and_absNorm_eq_pow
            rw [← carayol_minFac_eq_of_mem hp_ex.choose_spec.choose_spec.2.2.1
              hp_ex.choose_spec.choose_spec.2.1]
            exact hgp.2.2.2.2.2.2.2.1,
          by dsimp only [mkGen]; simpa [New.FinPlace.mem_comap] using
            (s.1.1.below F).asIdeal.exists_prime_and_absNorm_eq_pow.choose_spec.choose_spec.2.1,
          rfl⟩)
        eig
        (fun n ⟨wE, b⟩ ↦ by
          rw [heig_T]
          refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
          · subst hb; exact hT_corr n wE
          · subst hb; exact hS_corr n wE)
        S_words c_w I_b a_b h_b hh_b_int N_glob hN α
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    simpa [hwk_τ₀, RingHom.algebraMap_toAlgebra, hk1] using hj
  refine ⟨⟨r⟩, ε, hr_cont, h_good₀, ?_, fun wE hwE A hA ↦ ?_, fun u _ _ _ _ _ wE hwE _ _ _ _ A hA ↦ ?_⟩
  · rw [hε_emb]; exact h_jumps_at hR_ε
  · have hRA : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A :=
      bundle.hR_good wE hwE A hA
    let sT : σ := (⟨wE, hwE⟩, true)
    let sS : σ := (⟨wE, hwE⟩, false)
    let η_E := carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)
    let lam_e : ℂ := ((η_E.val.1 (New.locIdele wE (New.uniformizer wE)))⁻¹ : ℂˣ)
    have hθ_T : (New.ιℓ ∘ (carayolIntGenEig w ∘ mkGen)) sT = New.ιℓ (lam_e * a_T (wE.below F)) := by
      refine congrArg New.ιℓ ?_
      have hsh := hχ_sheet wE hwE _ _ (mkGen sT).hp _ (mkGen sT).hq (mkGen sT).hdvd (mkGen sT).hcop (mkGen sT).hmem
      simpa [sT, mkGen, lam_e, η_E] using carayolIntGenEig_eq_etaUntwist w (mkGen sT) (hGood_props wE hwE).2.2.2.2.2.1 hsh
    have hθ_S : (New.ιℓ ∘ (carayolIntGenEig w ∘ mkGen)) sS = New.ιℓ (lam_e ^ 2 * a_S (wE.below F)) := by
      refine congrArg New.ιℓ ?_
      have hsh := hχ_sheet wE hwE _ _ (mkGen sS).hp _ (mkGen sS).hq (mkGen sS).hdvd (mkGen sS).hcop (mkGen sS).hmem
      simpa [sS, mkGen, lam_e, η_E] using carayolIntGenEig_eq_etaUntwist w (mkGen sS) (hGood_props wE hwE).2.2.2.2.2.1 hsh
    exact carayol_splitPlace_eigenQuotient_away_and_at_ell (dY := dY) Fin.val h_eig
      (bundle.cover wE hwE) (bundle.hcover_wE wE hwE) sT sS
      (lam_e * a_T (wE.below F)) (lam_e ^ 2 * a_S (wE.below F))
      (fun n ↦ hT_corr n ⟨wE, hwE⟩) (fun n ↦ hS_corr n ⟨wE, hwE⟩)
      hθ_T hθ_S hA hRA
  · exact h_jumps_at (bundle.hR_good wE hwE A hA)

end WoodsHoleBridge

end Lib.HilbertGalois.Carayol
