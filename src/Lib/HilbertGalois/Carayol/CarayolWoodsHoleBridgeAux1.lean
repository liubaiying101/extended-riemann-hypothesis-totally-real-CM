module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceInterface
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChart
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoWoodsHoleReal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWoodsHoleCover
import Lib.TateThesis.LocalFieldAtPlace

/-!
# Carayol WoodsHole Bridge Helpers (Part 1): Pro-Iwahori Neat/Open Level & Augmented `EWP` Trace

1. `continuous_carayolLocalMatAt`, `isOpen_carayolProIwahoriLevel`,
   `carayolGPrimeNeatLevel_proIwahoriLevel`: openness and `CarayolGPrimeNeatLevel` for
   `K' = carayolProIwahoriLevel w₁ φ₁ K₀`.
2. `CarayolGPrimeTraceInterfaceEWP`: `CarayolGPrimeTraceInterface` augmented with `(E)`
   (`HEq E_dat.e₀ (Classical.choice hindef.1)`), `(W)` (right-`K'`-invariance of
   `gPrimeHeckeWeight`), and `(P)` (left-`K'`-stability of the Hecke kernel support).
3. `carayol_kugaSato_jumpsRelAt_of_gPrimeTraceEWP`: `JumpsRelAt r A OccursIn` for `{0, w.k τ₀ - 1}`
   from `CarayolGPrimeTraceInterfaceEWP` and `carayol_woodsHoleRealizationE_of_galoisCover_cast`.
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane CategoryTheory AlgebraicGeometry
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

private lemma continuous_quatCoord' {T : Type*} [TopologicalSpace T] {c₁ c₂ c₃ : T} (i : Fin 4) :
    Continuous (fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦
      QuaternionAlgebra.equivTuple c₁ c₂ c₃ x i) :=
  (continuous_apply i).comp continuous_induced_dom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ProIwahoriLevel

/-- Continuity of the local `GL₂(E_{w₁})` projection `carayolLocalMatAt w₁ φ₁`. -/
theorem continuous_carayolLocalMatAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    Continuous (carayolLocalMatAt (F := F) (D := D) w₁ φ₁) := by
  let E := cmCompositum F d
  let ev := carayolEvalAtE D E w₁
  have hev : Continuous (ev : carayolAdelicAlg D E → carayolLocalAlg D E w₁) :=
    continuous_induced_rng.mpr <| continuous_pi fun i ↦ by
      fin_cases i <;>
        [exact (New.continuous_evalAt w₁).comp (continuous_quatCoord' 0);
         exact (New.continuous_evalAt w₁).comp (continuous_quatCoord' 1);
         exact (New.continuous_evalAt w₁).comp (continuous_quatCoord' 2);
         exact (New.continuous_evalAt w₁).comp (continuous_quatCoord' 3)]
  let ψ := carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
  have hψ : Continuous (ψ : carayolLocalAlg D E w₁ → Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
    let e₁ : carayolLocalAlg D E w₁ := ⟨1, 0, 0, 0⟩
    let e₂ : carayolLocalAlg D E w₁ := ⟨0, 1, 0, 0⟩
    let e₃ : carayolLocalAlg D E w₁ := ⟨0, 0, 1, 0⟩
    let e₄ : carayolLocalAlg D E w₁ := ⟨0, 0, 0, 1⟩
    have hdec (x : carayolLocalAlg D E w₁) :
        ψ x = x.re • ψ e₁ + x.imI • ψ e₂ + x.imJ • ψ e₃ + x.imK • ψ e₄ := by
      have hsm (c : New.LocField w₁) (q : carayolLocalAlg D E w₁) :
          (c • q).re = c * q.re ∧ (c • q).imI = c * q.imI ∧
          (c • q).imJ = c * q.imJ ∧ (c • q).imK = c * q.imK :=
        ⟨QuaternionAlgebra.re_smul c q, QuaternionAlgebra.imI_smul c q,
         QuaternionAlgebra.imJ_smul c q, QuaternionAlgebra.imK_smul c q⟩
      have hx : x = x.re • e₁ + x.imI • e₂ + x.imJ • e₃ + x.imK • e₄ := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
        · rw [QuaternionAlgebra.re_add, QuaternionAlgebra.re_add, QuaternionAlgebra.re_add,
            (hsm _ _).1, (hsm _ _).1, (hsm _ _).1, (hsm _ _).1]; simp [e₁, e₂, e₃, e₄]
        · rw [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_add,
            (hsm _ _).2.1, (hsm _ _).2.1, (hsm _ _).2.1, (hsm _ _).2.1]; simp [e₁, e₂, e₃, e₄]
        · rw [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_add,
            (hsm _ _).2.2.1, (hsm _ _).2.2.1, (hsm _ _).2.2.1, (hsm _ _).2.2.1]
          simp [e₁, e₂, e₃, e₄]
        · rw [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_add,
            (hsm _ _).2.2.2, (hsm _ _).2.2.2, (hsm _ _).2.2.2, (hsm _ _).2.2.2]
          simp [e₁, e₂, e₃, e₄]
      conv_lhs => rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rw [show (fun x : carayolLocalAlg D E w₁ ↦ (ψ x) i j) =
        fun x ↦ x.re * (ψ e₁) i j + x.imI * (ψ e₂) i j +
          x.imJ * (ψ e₃) i j + x.imK * (ψ e₄) i j from
      funext fun x ↦ by rw [hdec x]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]]
    exact ((((continuous_quatCoord' 0).mul continuous_const).add
      ((continuous_quatCoord' 1).mul continuous_const)).add
      ((continuous_quatCoord' 2).mul continuous_const)).add
      ((continuous_quatCoord' 3).mul continuous_const)
  have hsub : Continuous ((carayolSimilAdelic D d).subtype :
      carayolSimilAdelic D d → carayolAdelicUnits D E) := continuous_induced_dom
  exact Units.continuous_iff.mpr
    ⟨((hψ.comp hev).comp Units.continuous_val).comp hsub,
     ((hψ.comp hev).comp Units.continuous_coe_inv).comp hsub⟩

/-- Openness of `carayolProIwahoriLevel w₁ φ₁ K₀` when `K₀` is open. -/
theorem isOpen_carayolProIwahoriLevel {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hK₀o : IsOpen (K₀ : Set (carayolSimilAdelic D d))) :
    IsOpen (carayolProIwahoriLevel w₁ φ₁ K₀ : Set (carayolSimilAdelic D d)) :=
  hK₀o.inter <| New.isOpen_proIwahori.preimage (continuous_carayolLocalMatAt w₁ φ₁)

/-- `CarayolGPrimeNeatLevel` passes from `K₀` to `carayolProIwahoriLevel w₁ φ₁ K₀`. -/
def carayolGPrimeNeatLevel_proIwahoriLevel {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hK₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀) :
    CarayolGPrimeNeatLevel D 𝒪 d (carayolProIwahoriLevel w₁ φ₁ K₀) where
  p_neat := hK₀.p_neat
  hp_prime := hK₀.hp_prime
  hp_deg := hK₀.hp_deg
  hp_5 := hK₀.hp_5
  hp_tor := hK₀.hp_tor
  hK_scale _ hk := hK₀.hK_scale _ hk.1
  hK_order _ hk := hK₀.hK_order _ hk.1
  hK_fac _ hk := hK₀.hK_fac _ hk.1
  hK_congr_p _ hk := hK₀.hK_congr_p _ hk.1

end ProIwahoriLevel

section AugmentedTraceInterface

/-- `CarayolGPrimeTraceInterface` augmented with `(E)` (`HEq E_dat.e₀ (Classical.choice hindef.1)`),
`(W)` (right-`K'`-invariance of `gPrimeHeckeWeight`), and `(P)` (left-`K'`-stability of `(I_pk, a_pk, h_pk)`),
matching the exact inputs of `carayol_woodsHoleRealizationE_of_galoisCover_cast`. -/
def CarayolGPrimeTraceInterfaceEWP : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
      (hindef : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F) (k : ℕ),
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
                  (∀ b : carayolCauchyIdx w τ₀,
                    (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
                     else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
                      LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)) ∧
                  HEq E_dat.e₀ (Classical.choice hindef.1) ∧
                  (∀ x, ∀ u ∈ K', gPrimeHeckeWeight D K' I_pk a_pk h_pk (x * u) =
                    gPrimeHeckeWeight D K' I_pk a_pk h_pk x) ∧
                  (∀ u ∈ K', ∀ q ∈ I_pk, a_pk q ≠ 0 →
                    ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h_pk q')⁻¹ * u * h_pk q ∈ K')

/-- Forgetful map `CarayolGPrimeTraceInterfaceEWP → CarayolGPrimeTraceInterface`. -/
theorem CarayolGPrimeTraceInterfaceEWP.toCarayolGPrimeTraceInterface
    (h : CarayolGPrimeTraceInterfaceEWP) : CarayolGPrimeTraceInterface := by
  intro F _ _ _ _ hdeg D τ₀ hsplit hindef w k hw2 hw3 hpar 𝒪 K hKo d _ _ w₁ hw₁ φ₁ hφ₁ f_D hf hf0
    ω_D hω χ_base hχ_cm hχ_conj hχ_ω hext isDual K₀ hK₀o hK₀neat hK₀_iw hK₀_fac a_T a_S haT haS σ
    gen hgen
  obtain ⟨Aop, hA⟩ := h F hdeg D τ₀ hsplit hindef w k hw2 hw3 hpar 𝒪 K hKo d w₁ hw₁ φ₁ hφ₁ f_D hf
    hf0 ω_D hω χ_base hχ_cm hχ_conj hχ_ω hext isDual K₀ hK₀o hK₀neat hK₀_iw hK₀_fac a_T a_S haT
    haS gen hgen
  refine ⟨Aop, fun S c h1 ↦ ⟨(hA S c h1).1, fun m hm ↦ ?_⟩⟩
  obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, hg₀, hint,
    hhyp, hinj, hsurj, hpt, htr, -, -, -⟩ := (hA S c h1).2 m hm
  exact ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, hg₀, hint,
    hhyp, hinj, hsurj, hpt, htr⟩

/-- Rewrites `C.K'` to `K'` inside `CarayolOrbitCover` so `G'CurveComponents` / `G'ConjOrbit` types
align definitionally with `K'`. -/
theorem realizationE_of_galoisCover_eqK' {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {G : CarayolGoodReductionDatum F (cmCompositum F d) R} {w : QuatWeight F} {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (I : CarayolKugaSatoGaloisInput G (kugaSatoExp w) eig S_words c_w)
    (K' : Subgroup (carayolSimilAdelic D d))
    (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
      UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (kugaSatoExp w))
    [Finite (C.K' ⧸ C.N.subgroupOf C.K')] (hCK' : C.K' = K')
    (hCι : ∀ γ, C.ι γ = carayolSimilRatPosToAdelic γ)
    (hCact : ∀ γ z, C.act γ z = carayolSimilActUHP τ₀ hindef.1 γ z)
    (hCρ : ∀ γ z v, C.ρ γ z v = carayolCanonRightMul hindef hindef.1 d γ z v)
    (𝒪' : D.QuatOrder) (α_pel : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (hCΛ : ∀ g z, C.Λ g z = (carayolCanonPeriodLattice hindef 𝒪' d α_pel Q b g z).toAddSubgroup)
    (N_glob : ℕ) (hN : 0 < N_glob) (cM : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (hcM : ∀ i, (cM i : cmCompositum F d) =
      2 * (N_glob : cmCompositum F d) ^ 2 * (α i : cmCompositum F d))
    (h : I.I₀ → carayolSimilAdelic D d)
    (hc : ∀ a, (C.pt a).down ≫ I.c_leg = C.dat a)
    (hu : ∀ q a, (C.pt a).down ≫ I.u q =
      C.dat (a.1, a.2.1 * h q, fun i ↦ carayolCMActionLin τ₀ d a.1 (cM i) (a.2.2 i)))
    (hdeep : ∀ q ∈ I.β.support, ∀ n ∈ C.N, (h q)⁻¹ * n * h q ∈ K')
    (I_pk : Finset I.I₀) (a_pk : I.I₀ → ℂ)
    (hβ : ∀ q, I.β q = if q ∈ I_pk then a_pk q else 0)
    (hW : ∀ x, ∀ u ∈ K', gPrimeHeckeWeight D K' I_pk a_pk h (x * u) =
      gPrimeHeckeWeight D K' I_pk a_pk h x)
    (hP : ∀ u ∈ K', ∀ q ∈ I_pk, a_pk q ≠ 0 →
      ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h q')⁻¹ * u * h q ∈ K')
    (hE : HEq E_dat.e₀ (Classical.choice hindef.1))
    (comp : E_dat.J → G'CurveComponents D d K')
    (orb : ∀ j : E_dat.J, G'ConjOrbit D K' (comp j).out)
    (C_geom : ℂ) (hCg : C_geom ≠ 0)
    (hinjC : ∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) →
      j₁ = j₂)
    (hsurjC : ∀ (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' c.out),
      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hindef.1 o.out z₀ = z₀) →
      (∃ q ∈ I_pk, a_pk q ≠ 0 ∧
        c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h q ∈ K') →
      ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o)
    (hpt : ∀ j ∈ E_dat.J₀,
      (hD ▸ ((E_dat.ε j : cmCompositum F d) •
          quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
        ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
        C_geom * gPrimeHeckeWeight D K' I_pk a_pk h
          ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out))
    (hΨ_hol : ∀ g (z₀ : UpperHalfPlane) m₀,
      New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀))
    (hΨ_imm : ∀ g (z₀ : UpperHalfPlane) m₀, New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀)) :
    Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α) := by
  let C' : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
      UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (kugaSatoExp w) :=
    { C with
      K' := K'
      N_le := hCK' ▸ C.N_le
      Λ_K := fun g z k hk ↦ C.Λ_K g z k (hCK'.symm ▸ hk)
      dat_eq_iff := fun a b ↦ (C.dat_eq_iff a b).trans (by simp [hCK'])
      free := fun g γ z hmem hz ↦ C.free g γ z (hCK'.symm ▸ hmem) hz }
  have : Finite (C'.K' ⧸ C'.N.subgroupOf C'.K') := by
    change Finite (K' ⧸ C.N.subgroupOf K')
    rw [← hCK']; infer_instance
  exact carayol_woodsHoleRealizationE_of_galoisCover_cast hindef E_dat hD hτ eig S_words c_w α I
    C' hCι hCact hCρ 𝒪' α_pel Q b hCΛ N_glob hN cM hcM h hc hu hdeep I_pk a_pk hβ hW hP hE
    comp orb C_geom hCg hinjC hsurjC hpt hΨ_hol hΨ_imm

end AugmentedTraceInterface

end Lib.HilbertGalois.Carayol
