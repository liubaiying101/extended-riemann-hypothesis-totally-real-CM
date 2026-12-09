module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceInterface
import Lib.HilbertGalois.Carayol.CarayolGPrimeBasis
import Lib.HilbertGalois.Carayol.CarayolJumpEpsRealization

/-!
# Kuga–Sato Woods Hole Assembly: `G'` Elliptic Trace ⟹ Hodge–Tate Jumps `{0, w.k τ₀ - 1}`

Wires `CarayolGPrimeTraceInterface` (analytic side, both `isDual = false` / `h = w.k τ₀ - 1` and
`isDual = true` / `h = 0`) against `CarayolWoodsHoleRealizationE` (geometric side) through
`carayol_jump_{top,zero}_ne_zero_of_trace_match_eps`:

1. `CarayolGPrimeOrbitContract`: the exact orbit-data contract exported by
   `CarayolGPrimeTraceInterface` for one `(S_words, c_w, m)`, consumed by the geometric side.
2. `carayol_kugaSato_jump_ne_zero_of_gPrimeTrace`: nonvanishing of the Hodge–Tate jump of `eig.r`
   at `h = w.k τ₀ - 1` (`isDual = false`) and `h = 0` (`isDual = true`), given realizations of
   every contract datum.
3. `carayol_jumpsRelAt_occursIn_of_jump_ne_zero`: bridge from pointwise `New.Period.jump ≠ 0` to
   `New.GaloisRep.JumpsRelAt … OccursIn` at a single complex embedding.
4. `carayol_kugaSato_jumpsRelAt_of_gPrimeTrace`: `OccursIn {0, w.k τ₀ - 1}` at
   `algebraMap (cmCompositum F d) ℂ` for the eigen-quotient `r` of `H^*(A^ν)`.
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane CategoryTheory AlgebraicGeometry
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Orbit-data contract** exported by `CarayolGPrimeTraceInterface` for one `(S_words, c_w, m)`:
integrality of `h_b`, exclusion of non-elliptic coincidences, bijection of `E_dat.J₀` with the
elliptic `G'`-conjugacy orbits meeting the support of the Hecke kernel `(I_pk, a_pk, h_pk)`, and
the per-orbit identities `ε j • ι(γ_pt j) = N_glob ^ 2 • o⁻¹` and
`c_pt j * ∏ det ^ detPow = C_geom * gPrimeHeckeWeight`. -/
def CarayolGPrimeOrbitContract {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (K' : Subgroup (carayolSimilAdelic D d)) {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    {ι_b : Type} (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
    (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D)
    (N_glob : ℕ) (C_geom : ℂ) (comp : E_dat.J → G'CurveComponents D d K')
    (orb : ∀ j : E_dat.J, G'ConjOrbit D K' (comp j).out) : Prop :=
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
        ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out))

/-- **Pointwise jumps ⟹ `JumpsRelAt … OccursIn`** at a single complex embedding `σ₀`: if every
`u ∈ J₀` is a Hodge–Tate jump of `r` at every local datum `(L, γ, g)` at `A` whose induced complex
embedding `ιℓ⁻¹ ∘ g⁻¹ ∘ L.e` restricts to `σ₀`, then `J₀` occurs in the jumps of `r` at `σ₀`. -/
theorem carayol_jumpsRelAt_occursIn_of_jump_ne_zero {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω] {N : ℕ}
    (r : New.GalRep ℓ E (Fin N)) (A : New.ClosurePlace) (σ₀ : E →+* ℂ) (J₀ : Multiset ℤ)
    (h : ∀ (L : New.GaloisRep.PadicPlaceEmbedding E A ℓ) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ])
      (g : New.Gp ℓ), (∀ x : PadicAlgCl ℓ, γ x = ↑(g x)) →
      (∀ y : E, g (New.ιℓ (σ₀ y)) = L.e (algebraMap E New.Ω y)) →
      ∀ u ∈ J₀, New.Period.jump (New.GaloisRep.decompRep r A) γ u ≠ 0) :
    New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn (fun σ ↦ if σ = σ₀ then J₀ else 0) := by
  intro L γ g hγ u hcount
  by_cases hσ : RingHom.comp New.ιℓ.symm
      (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E New.Ω)) : E →+* PadicAlgCl ℓ) = σ₀
  · have hu : u ∈ J₀ := by simpa [hσ] using hcount
    refine h L γ g hγ (fun y ↦ ?_) u hu
    have hy := congrArg (fun f : E →+* ℂ ↦ New.ιℓ (f y)) hσ
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at hy
    rw [← hy]
    exact AlgEquiv.apply_symm_apply g _
  · exact (hcount (by simp [hσ])).elim

section Assembly

variable (hTI : CarayolGPrimeTraceInterface) (hdeg : 2 ≤ Module.finrank ℚ F)
  {D : QuatAlg F} {τ₀ : InfinitePlace F} (hsplit : D.IsSplitAtInfPlace τ₀)
  (hindef : D.IsIndefiniteCurveQuat τ₀) {w : QuatWeight F} {k : ℕ}
  (hw2 : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
  (hpar : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
  (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
  {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {w₁ : New.FinPlace (cmCompositum F d)} (hw₁ : star w₁ ≠ w₁)
  {φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
    Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))}
  (hφ₁ : IsMaximalCompactAt D K (w₁.below F) φ₁)
  {f_D : IndefQuatFn D τ₀ w} (hf : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf0 : f_D ≠ 0)
  {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
  (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
  {χ_base : New.AlgHeckeChar (cmCompositum F d)}
  (hχ_cm : ∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
  (hχ_conj : ∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
  (hχ_ω : ∀ a : (New.𝔸f F)ˣ,
    χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
  (hext : carayolSimilExtend f_D χ_base.val.1 ≠ 0)
  {K₀ : Subgroup (carayolSimilAdelic D d)} (hK₀o : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
  (hK₀neat : CarayolGPrimeNeatLevel D 𝒪 d K₀)
  (hK₀_iw : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
    M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
  {a_T a_S : New.FinPlace F → ℂ}
  (haT : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D)
  (haS : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → ∀ z g,
    f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g)
  {σ : Type} (gen : σ → CarayolIntSplitGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
  (hgen : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).gen.w.below F),
    carayolSplitUnitElem (gen s).gen.w (gen s).gen.hstar
      (Units.map (gen s).gen.φ_v.symm.toMonoidHom M) ∈ K₀)
  (hK'o : IsOpen (carayolProIwahoriLevel w₁ φ₁ K₀ : Set (carayolSimilAdelic D d)))
  (hK'neat : CarayolGPrimeNeatLevel D 𝒪 d (carayolProIwahoriLevel w₁ φ₁ K₀))
  {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
  {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
  [Algebra (cmCompositum F d) ℂ] {G : CarayolGoodReductionDatum F (cmCompositum F d) R}
  {A : New.ClosurePlace}

include hTI hdeg hindef hw2 hw3 hpar hKo hw₁ hφ₁ hf hf0 hω hχ_cm hχ_conj hχ_ω hext hK₀o hK₀neat
  hK₀_iw haT haS hgen hK'o hK'neat in
/-- **Woods Hole jump nonvanishing from the `G'` elliptic trace interface**: for
`isDual = false` the top jump `h = w.k τ₀ - 1`, and for `isDual = true` the bottom jump `h = 0`,
of `eig.r` at `(A, eig.γ_gp)` is nonzero, provided every orbit datum satisfying
`CarayolGPrimeOrbitContract` is realized by a `CarayolWoodsHoleRealizationE` on `A^ν`. -/
theorem carayol_kugaSato_jump_ne_zero_of_gPrimeTrace (isDual : Bool)
    (hK₀_fac : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      χ_base.val.1 e_u = 1 ∧ q_u ∈ (if isDual then carayolDualLevel D K ω_D else K) ∧
      Valued.v (e_u.val w₁ - 1) < 1)
    [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (hθ : eig.θ = carayolIntGenEig w ∘ gen)
    (h_realize : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ) {ι_b : Type}
      (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
      (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (N_glob : ℕ) (C_geom : ℂ)
      (comp : E_dat.J → G'CurveComponents D d (carayolProIwahoriLevel w₁ φ₁ K₀))
      (orb : ∀ j : E_dat.J, G'ConjOrbit D (carayolProIwahoriLevel w₁ φ₁ K₀) (comp j).out),
      E_dat.τ₀ = τ₀ →
      CarayolGPrimeOrbitContract hsplit w 𝒪 (carayolProIwahoriLevel w₁ φ₁ K₀) gen S_words c_w
        I_b a_b h_b E_dat hD N_glob C_geom comp orb →
      ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
        Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) :
    New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp
      (if isDual then 0 else ((w.k τ₀ - 1 : ℕ) : ℤ)) ≠ 0 := by
  obtain ⟨Aop, hA⟩ := hTI F hdeg D τ₀ hsplit hindef w k hw2 hw3 hpar 𝒪 K hKo d w₁ hw₁ φ₁ hφ₁
    f_D hf hf0 ω_D hω χ_base hχ_cm hχ_conj hχ_ω hext isDual K₀ hK₀o hK₀neat hK₀_iw hK₀_fac
    a_T a_S haT haS gen hgen
  have hfin (b : carayolCauchyIdx w τ₀) : Module.Finite ℂ (IndefGPrimeForms D τ₀ hsplit d
      (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
        else carayolCauchyWeight w τ₀ b.1)
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) (carayolProIwahoriLevel w₁ φ₁ K₀)) :=
    finiteDimensional_indefGPrimeForms D τ₀ hdeg hindef hsplit 𝒪
      (by cases isDual <;> simpa [carayolDualWeight, carayolCauchyWeight] using hw2 τ₀)
      _ hK'o hK'neat
  have hnil (S : Finset (List σ)) (c : List σ → ℂ)
      (h1 : ∑ L ∈ S, c L * (L.map eig.θ).prod = 1) := hA S c (hθ ▸ h1)
  cases isDual
  · refine carayol_jump_top_ne_zero_of_trace_match_eps hw2 τ₀ eig _ Aop
      (fun S c h1 ↦ (hnil S c h1).1) fun S c h1 m hm ↦ ?_
    obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, hg₀, hint,
      hhyp, hinj, hsurj, hpt, htr⟩ := (hnil S c h1).2 m hm
    exact ⟨E_dat, hτ, 1, one_ne_zero,
      h_realize S c I_b a_b h_b E_dat hD N_glob C_geom comp orb hτ
        ⟨hN, hC, h𝒪, hg₀, hint, hhyp, hinj, hsurj, hpt⟩,
      fun b ↦ (htr b).trans (one_mul _).symm⟩
  · refine carayol_jump_zero_ne_zero_of_trace_match_eps hw2 τ₀ eig _ Aop
      (fun S c h1 ↦ (hnil S c h1).1) fun S c h1 m hm ↦ ?_
    obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, hg₀, hint,
      hhyp, hinj, hsurj, hpt, htr⟩ := (hnil S c h1).2 m hm
    exact ⟨E_dat, hτ, 1, one_ne_zero,
      h_realize S c I_b a_b h_b E_dat hD N_glob C_geom comp orb hτ
        ⟨hN, hC, h𝒪, hg₀, hint, hhyp, hinj, hsurj, hpt⟩,
      fun b ↦ (htr b).trans (one_mul _).symm⟩

end Assembly

end Lib.HilbertGalois.Carayol
