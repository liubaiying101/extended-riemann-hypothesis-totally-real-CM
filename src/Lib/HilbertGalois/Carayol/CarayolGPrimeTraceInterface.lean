module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStarMat
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
public import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# Analytic–Geometric Interface for the `G'` Elliptic Trace Formula (`CarayolGPrimeTraceInterface`)

Isolates the unified integral `c_w`-shifted `G'` Bergman/Selberg elliptic orbital trace and
non-nilpotent operator contract discharged by `CarayolGPrimeHeckeTransfer` and consumed uniformly
for both `isDual = false` (`h = k - 1`) and `isDual = true` (`h = 0`).
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Unified Integral `G'` Elliptic Trace Interface**: discharged by `CarayolGPrimeHeckeTransfer`
and consumed uniformly for both `isDual = false` (`h = k - 1`) and `isDual = true` (`h = 0`). -/
def CarayolGPrimeTraceInterface : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
      D.IsIndefiniteCurveQuat τ₀ →
      ∀ (w : QuatWeight F) (k : ℕ),
        (∀ τ, 2 ≤ w.k τ) → 3 ≤ w.k τ₀ → (∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
        ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic), IsOpen (K : Set D.QuatAdelic) →
        ∀ (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
          (w₁ : New.FinPlace (cmCompositum F d)), star w₁ ≠ w₁ →
          ∀ (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
            Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))),
          IsMaximalCompactAt D K (w₁.below F) φ₁ →
          ∀ (f_D : IndefQuatFn D τ₀ w), f_D ∈ IndefQuatForms D τ₀ hsplit w K → f_D ≠ 0 →
          ∀ (ω_D : (New.𝔸f F)ˣ →* ℂˣ),
            (∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) →
          ∀ (χ_base : New.AlgHeckeChar (cmCompositum F d)),
            (∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ) →
            (∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ) →
            (∀ a : (New.𝔸f F)ˣ, χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a) →
            carayolSimilExtend f_D χ_base.val.1 ≠ 0 →
          ∀ (isDual : Bool) (K₀ : Subgroup (carayolSimilAdelic D d)),
            IsOpen (K₀ : Set (carayolSimilAdelic D d)) → CarayolGPrimeNeatLevel D 𝒪 d K₀ →
            (∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)), M.val.det = 1 → ∀ hdet,
              carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀) →
            (∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
              e_u ∈ New.idelesUnitOff ∅ ∧
              u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
                carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
              χ_base.val.1 e_u = 1 ∧ q_u ∈ (if isDual then carayolDualLevel D K ω_D else K) ∧
              Valued.v (e_u.val w₁ - 1) < 1) →
          ∀ (a_T a_S : New.FinPlace F → ℂ),
            (∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D) →
            (∀ v φ_v, IsMaximalCompactAt D K v φ_v → ∀ z g,
              f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g) →
          ∀ {σ : Type} (gen : σ → CarayolIntSplitGen D K (w₁.below F) d χ_base.val.1 a_T a_S),
            (∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).gen.w.below F),
              carayolSplitUnitElem (gen s).gen.w (gen s).gen.hstar (Units.map (gen s).gen.φ_v.symm.toMonoidHom M) ∈ K₀) →
            let K' := carayolProIwahoriLevel w₁ φ₁ K₀
            let X := fun b : carayolCauchyIdx w τ₀ ↦ IndefGPrimeForms D τ₀ hsplit d
              (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k else carayolCauchyWeight w τ₀ b.1)
              (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) K'
            ∃ Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b),
              ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
                ∑ L ∈ S_words, c_w L * (L.map (carayolIntGenEig w ∘ gen)).prod = 1 →
                ¬ IsNilpotent (Aop S_words c_w ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩) ∧
                ∀ m : ℕ, 1 ≤ m →
                  ∃ (ι_b : Type) (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
                    (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
                    (N_glob : ℕ) (C_geom : ℂ) (comp : E_dat.J → G'CurveComponents D d K')
                    (orb : ∀ j : E_dat.J, G'ConjOrbit D K' (comp j).out),
                    0 < N_glob ∧ C_geom ≠ 0 ∧ (hD ▸ E_dat.𝒪) = 𝒪 ∧ (∀ j, E_dat.g₀_pt j = 1) ∧
                    (∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
                    letI : ∀ L : List σ, Fintype (CarayolIntWordIdx gen L) := fun _ ↦ Fintype.ofFinite _
                    let I_pk := I_b ×ˢ (S_words.sigma fun L ↦ (Finset.univ : Finset (CarayolIntWordIdx gen L)))
                    let a_pk := fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦ a_b q.1 * c_w q.2.1
                    let h_pk := fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦
                      h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2
                    (∀ (c : G'CurveComponents D d K') (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀)
                      (e_γ : (cmCompositum F d)ˣ),
                      γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
                      (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 →
                      ∀ q ∈ I_pk, c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out * h_pk q ∉ K') ∧
                    (∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂) ∧
                    (∀ (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' c.out),
                      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) →
                      (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q ∈ K') →
                      ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o) ∧
                    (∀ j ∈ E_dat.J₀,
                      (hD ▸ ((E_dat.ε j : cmCompositum F d) •
                        quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
                        ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
                      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
                          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
                        C_geom * gPrimeHeckeWeight D K' I_pk a_pk h_pk
                          ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out)) ∧
                    ∀ b : carayolCauchyIdx w τ₀,
                      (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
                       else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
                        LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)

end Lib.HilbertGalois.Carayol
