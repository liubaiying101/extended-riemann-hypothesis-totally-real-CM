module

public import Lib.HilbertGalois.Carayol.CarayolWoodsHoleBridgeAux1
import Lib.HilbertGalois.Carayol.CarayolGPrimeBasis
import Lib.HilbertGalois.Carayol.CarayolJumpEpsRealization
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWoodsHole

/-!
# Carayol WoodsHole Bridge Helpers (Part 3): `JumpsRelAt` from `CarayolGPrimeTraceInterfaceEWP`

Proves `carayol_kugaSato_jumpsRelAt_of_gPrimeTraceEWP`, discharging `JumpsRelAt r A OccursIn` for
`{0, w.k τ₀ - 1}` directly from `CarayolGPrimeTraceInterfaceEWP` and the geometric Galois-cover
data of `carayol_woodsHoleRealizationE_of_galoisCover_cast`.
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane CategoryTheory AlgebraicGeometry
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma realizationE_of_eqI₀ {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
    {w₁ : New.FinPlace (cmCompositum F d)}
    {φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))}
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} {gen : σ → CarayolIntSplitGen D K (w₁.below F) d χ₀ a_T a_S}
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {G : CarayolGoodReductionDatum F (cmCompositum F d) R}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    {ι_b : Type} (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
    (N_glob : ℕ) (hN : 0 < N_glob) (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (I : CarayolKugaSatoGaloisInput G (kugaSatoExp w) eig S_words c_w)
    (Finst : ∀ L : List σ, Fintype (CarayolIntWordIdx gen L))
    (hI₀ : I.I₀ = ({ i : ι_b // i ∈ I_b } × Σ L : { L : List σ // L ∈ S_words }, CarayolIntWordIdx gen L.1))
    (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
      UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (kugaSatoExp w))
    (hfinC : Finite (C.K' ⧸ C.N.subgroupOf C.K'))
    (hCK' : C.K' = carayolProIwahoriLevel w₁ φ₁ K₀)
    (hCι : ∀ γ, C.ι γ = carayolSimilRatPosToAdelic γ)
    (hCact : ∀ γ z, C.act γ z = carayolSimilActUHP τ₀ hindef.1 γ z)
    (hCρ : ∀ γ z v, C.ρ γ z v = carayolCanonRightMul hindef hindef.1 d γ z v)
    (𝒪' : D.QuatOrder) (α_pel : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b' : ℕ → ℤ)
    (hCΛ : ∀ g z, C.Λ g z = (carayolCanonPeriodLattice hindef 𝒪' d α_pel Q b' g z).toAddSubgroup)
    (hc : ∀ a, (C.pt a).down ≫ I.c_leg = C.dat a)
    (hu' : ∀ q a, (C.pt a).down ≫ I.u q = C.dat (a.1,
      a.2.1 * (h_b (hI₀ ▸ q).1.1 * carayolIntWordElem gen (hI₀ ▸ q).2.1.1 (hI₀ ▸ q).2.2),
      fun i ↦ carayolCMActionLin τ₀ d a.1 (2 * (N_glob : 𝓞 (cmCompositum F d)) ^ 2 * α i)
        (a.2.2 i)))
    (hdeep : ∀ q ∈ I.β.support, ∀ n ∈ C.N,
      (h_b (hI₀ ▸ q).1.1 * carayolIntWordElem gen (hI₀ ▸ q).2.1.1 (hI₀ ▸ q).2.2)⁻¹ * n *
        (h_b (hI₀ ▸ q).1.1 * carayolIntWordElem gen (hI₀ ▸ q).2.1.1 (hI₀ ▸ q).2.2) ∈
        carayolProIwahoriLevel w₁ φ₁ K₀)
    (hβ : ∀ q, I.β q = a_b (hI₀ ▸ q).1.1 * c_w (hI₀ ▸ q).2.1.1)
    (hW : ∀ x, ∀ u ∈ carayolProIwahoriLevel w₁ φ₁ K₀,
      gPrimeHeckeWeight D (carayolProIwahoriLevel w₁ φ₁ K₀)
        (I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L))))
        (fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦ a_b q.1 * c_w q.2.1)
        (fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦
          h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2) (x * u) =
      gPrimeHeckeWeight D (carayolProIwahoriLevel w₁ φ₁ K₀)
        (I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L))))
        (fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦ a_b q.1 * c_w q.2.1)
        (fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦
          h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2) x)
    (hP : ∀ u ∈ carayolProIwahoriLevel w₁ φ₁ K₀,
      ∀ q ∈ I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L))),
      a_b q.1 * c_w q.2.1 ≠ 0 →
      ∃ q' ∈ I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L))),
        a_b q'.1 * c_w q'.2.1 ≠ 0 ∧
        (h_b q'.1 * carayolIntWordElem gen q'.2.1 q'.2.2)⁻¹ * u *
          (h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2) ∈
          carayolProIwahoriLevel w₁ φ₁ K₀)
    (hE : HEq E_dat.e₀ (Classical.choice hindef.1))
    (comp : E_dat.J → G'CurveComponents D d (carayolProIwahoriLevel w₁ φ₁ K₀))
    (orb : ∀ j : E_dat.J, G'ConjOrbit D (carayolProIwahoriLevel w₁ φ₁ K₀) (comp j).out)
    (C_geom : ℂ) (hC : C_geom ≠ 0)
    (hinjC : ∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) →
      j₁ = j₂)
    (hsurjC : ∀ (c : G'CurveComponents D d (carayolProIwahoriLevel w₁ φ₁ K₀))
      (o : G'ConjOrbit D (carayolProIwahoriLevel w₁ φ₁ K₀) c.out),
      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hindef.1 o.out z₀ = z₀) →
      (∃ q ∈ I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L))),
        a_b q.1 * c_w q.2.1 ≠ 0 ∧
        c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out *
          (h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2) ∈
          carayolProIwahoriLevel w₁ φ₁ K₀) →
      ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o)
    (hpt : ∀ j ∈ E_dat.J₀,
      (hD ▸ ((E_dat.ε j : cmCompositum F d) •
        quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
        ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
        C_geom * gPrimeHeckeWeight D (carayolProIwahoriLevel w₁ φ₁ K₀)
          (I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L))))
          (fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦ a_b q.1 * c_w q.2.1)
          (fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦
            h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2)
          ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out))
    (hΨ_hol : ∀ g (z₀ : UpperHalfPlane) m₀,
      New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀))
    (hΨ_imm : ∀ g (z₀ : UpperHalfPlane) m₀, New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀)) :
    Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α) := by
  have : Finite (C.K' ⧸ C.N.subgroupOf C.K') := hfinC
  let cM : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d) :=
    fun i ↦ 2 * (N_glob : 𝓞 (cmCompositum F d)) ^ 2 * α i
  have hcM : ∀ i, (cM i : cmCompositum F d) =
      2 * (N_glob : cmCompositum F d) ^ 2 * (α i : cmCompositum F d) := fun i ↦ by
    dsimp [cM]; push_cast; rfl
  let J := ι_b × Σ L : List σ, CarayolIntWordIdx gen L
  let J_sub := { i : ι_b // i ∈ I_b } × Σ L : { L : List σ // L ∈ S_words }, CarayolIntWordIdx gen L.1
  let _ : ∀ L : List σ, Fintype (CarayolIntWordIdx gen L) := Finst
  let _ : Fintype J_sub := inferInstance
  let I_pk0 : Finset J := I_b ×ˢ (S_words.sigma fun L ↦ (@Finset.univ _ (Finst L)))
  let a_pk0 : J → ℂ := fun q ↦ a_b q.1 * c_w q.2.1
  let h_pk0 : J → carayolSimilAdelic D d := fun q ↦ h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2
  let e : I.I₀ ≃ J_sub := Equiv.cast hI₀
  have he_eq (q : I.I₀) : Equiv.cast hI₀ q = (hI₀ ▸ q) := rfl
  let emb : J_sub → J := fun q ↦ (q.1.1, ⟨q.2.1.1, q.2.2⟩)
  have hemb_mem (q : J_sub) : emb q ∈ I_pk0 :=
    Finset.mem_product.mpr ⟨q.1.2, Finset.mem_sigma.mpr ⟨q.2.1.2, Finset.mem_univ _⟩⟩
  let h : I.I₀ → carayolSimilAdelic D d := fun q ↦ h_pk0 (emb (e q))
  let _ : Fintype I.I₀ := Fintype.ofEquiv J_sub e.symm
  let I_pk : Finset I.I₀ := Finset.univ
  let a_pk : I.I₀ → ℂ := fun q ↦ a_pk0 (emb (e q))
  have hwt : ∀ x, gPrimeHeckeWeight D (carayolProIwahoriLevel w₁ φ₁ K₀) I_pk a_pk h x =
      gPrimeHeckeWeight D (carayolProIwahoriLevel w₁ φ₁ K₀) I_pk0 a_pk0 h_pk0 x := fun x ↦ by
    unfold gPrimeHeckeWeight
    refine Finset.sum_bij (fun q _ ↦ emb (e q)) (fun q _ ↦ hemb_mem (e q))
      (fun q₁ _ q₂ _ h12 ↦ e.injective ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · rcases eq₁ : e q₁ with ⟨⟨i₁, hi₁⟩, ⟨L₁, hL₁⟩, p₁⟩
      rcases eq₂ : e q₂ with ⟨⟨i₂, hi₂⟩, ⟨L₂, hL₂⟩, p₂⟩
      rw [eq₁, eq₂] at h12
      have h1 : i₁ = i₂ := congrArg Prod.fst h12
      have h2 : (⟨L₁, p₁⟩ : Σ L, CarayolIntWordIdx gen L) = ⟨L₂, p₂⟩ := congrArg Prod.snd h12
      subst h1
      have hL : L₁ = L₂ := congrArg Sigma.fst h2
      subst hL
      have hp : p₁ = p₂ := eq_of_heq (Sigma.mk.inj h2).2
      subst hp; rfl
    · obtain ⟨hi, hLp⟩ := Finset.mem_product.mp hq
      obtain ⟨hL, -⟩ := Finset.mem_sigma.mp hLp
      exact ⟨e.symm (⟨q.1, hi⟩, ⟨⟨q.2.1, hL⟩, q.2.2⟩), Finset.mem_univ _, by
        dsimp only [emb]; rw [Equiv.apply_symm_apply]⟩
  refine realizationE_of_galoisCover_eqK' hindef E_dat hD hτ eig S_words c_w α I
    (carayolProIwahoriLevel w₁ φ₁ K₀) C hCK' hCι hCact hCρ 𝒪' α_pel Q b' hCΛ N_glob hN
    cM hcM h hc
    (fun q a ↦ by dsimp only [h, h_pk0, emb, cM, e]; rw [he_eq q]; exact hu' q a)
    (fun q hq n hn ↦ by dsimp only [h, h_pk0, emb, e]; rw [he_eq q]; exact hdeep q hq n hn)
    I_pk a_pk
    (fun q ↦ by simp only [I_pk, Finset.mem_univ, ite_true, a_pk, a_pk0, emb, e, he_eq]; exact hβ q)
    (fun x u hu_K' ↦ by rw [hwt, hwt]; exact hW x u hu_K')
    (fun u hu_K' q _ haq ↦ ?_)
    hE comp orb C_geom hC hinjC
    (fun c o ho ⟨q, _, haq, hmem⟩ ↦ hsurjC c o ho ⟨emb (e q), hemb_mem (e q), haq, hmem⟩)
    (fun j hj ↦ ⟨(hpt j hj).1, by simpa only [hwt] using (hpt j hj).2⟩)
    hΨ_hol hΨ_imm
  · obtain ⟨q', hq', haq', hmem'⟩ := hP u hu_K' (emb (e q)) (hemb_mem (e q)) haq
    obtain ⟨hi', hLp'⟩ := Finset.mem_product.mp hq'
    obtain ⟨hL', -⟩ := Finset.mem_sigma.mp hLp'
    refine ⟨e.symm (⟨q'.1, hi'⟩, ⟨⟨q'.2.1, hL'⟩, q'.2.2⟩), Finset.mem_univ _, ?_, ?_⟩
    · dsimp only [a_pk, emb]; rw [Equiv.apply_symm_apply]; exact haq'
    · dsimp only [h, emb]; rw [Equiv.apply_symm_apply]; exact hmem'

/-- `OccursIn {0, w.k τ₀ - 1}` directly from `CarayolGPrimeTraceInterfaceEWP` and the
`carayol_woodsHoleRealizationE_of_galoisCover_cast` geometric cover package. -/
theorem carayol_kugaSato_jumpsRelAt_of_gPrimeTraceEWP (hTI : CarayolGPrimeTraceInterfaceEWP)
    (hdeg : 2 ≤ Module.finrank ℚ F) {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {w : QuatWeight F} {k : ℕ} (hw2 : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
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
    (hK₀_fac : ∀ u ∈ K₀,
      ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
        e_u ∈ New.idelesUnitOff ∅ ∧
        u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
          carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
        χ_base.val.1 e_u = 1 ∧ q_u ∈ carayolDualLevel D K ω_D ∧
        Valued.v (e_u.val w₁ - 1) < 1)
    {a_T a_S : New.FinPlace F → ℂ}
    (haT : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D)
    (haS : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → ∀ z g,
      f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g)
    {σ : Type} (gen : σ → CarayolIntSplitGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
    (hgen : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).gen.w.below F),
      carayolSplitUnitElem (gen s).gen.w (gen s).gen.hstar
        (Units.map (gen s).gen.φ_v.symm.toMonoidHom M) ∈ K₀)
    {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    [Algebra (cmCompositum F d) ℂ] {G : CarayolGoodReductionDatum F (cmCompositum F d) R}
    (A : New.ClosurePlace)
    (T : ∀ n : Fin (2 * (kugaSatoExp w * carayolAbelianDim F + 1) + 1), σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
        (.op (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w)))))
    (hT_gal : ∀ n s (g : Gal(New.Ω / cmCompositum F d)), Commute (T n s)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω / cmCompositum F d)
        (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w)) n.1 g))
    (hTT : ∀ n s t, Commute (T n s) (T n t))
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A)
    {N : ℕ} (r : New.GalRep ℓ (cmCompositum F d) (Fin N))
    (Fmap : ∀ n : Fin (2 * (kugaSatoExp w * carayolAbelianDim F + 1) + 1),
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
        (.op (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))) →ₗ[ℚ_[ℓ]]
        Fin N → PadicAlgCl ℓ)
    (h_eig : New.Variety.IsEigenQuotient
      (fun n : Fin (2 * (kugaSatoExp w * carayolAbelianDim F + 1) + 1) ↦
        New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
          Gal(New.Ω / cmCompositum F d)
          (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w)) n.1)
      T (New.ιℓ ∘ (carayolIntGenEig w ∘ gen)) r Fmap)
    (h_cov : ∀ [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
      (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A), eig.T = T →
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
            (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀))) :
    New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
      (fun σ' ↦ if σ' = algebraMap (cmCompositum F d) ℂ
        then ({0, ((w.k τ₀ - 1 : ℕ) : ℤ)} : Multiset ℤ) else 0) := by
  have hK'o := isOpen_carayolProIwahoriLevel w₁ φ₁ hK₀o
  have hK'neat := carayolGPrimeNeatLevel_proIwahoriLevel w₁ φ₁ hK₀neat
  refine carayol_jumpsRelAt_occursIn_of_jump_ne_zero r A (algebraMap (cmCompositum F d) ℂ)
    ({0, ((w.k τ₀ - 1 : ℕ) : ℤ)} : Multiset ℤ) fun L γ g hγ hemb u hu ↦ ?_
  let eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A :=
    { T := T, hT_gal := hT_gal, hTT := hTT, θ := carayolIntGenEig w ∘ gen, hR := hR, N := N,
      r := r, Fmap := Fmap,
      h_eig := { h_eig with map_equivariant := fun i g' x ↦ h_eig.map_equivariant i g'.1 x },
      γ_gp := γ, a := g, ha := hγ, h_emb := hemb }
  have hjump (isDual : Bool) :
      New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp
        (if isDual then 0 else ((w.k τ₀ - 1 : ℕ) : ℤ)) ≠ 0 := by
    have hK₀_fac' : ∀ u' ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
        e_u ∈ New.idelesUnitOff ∅ ∧
        u'.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
          carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
        χ_base.val.1 e_u = 1 ∧ q_u ∈ (if isDual then carayolDualLevel D K ω_D else K) ∧
        Valued.v (e_u.val w₁ - 1) < 1 := fun u' hu' ↦ by
      obtain ⟨e_u, q_u, he, hfac, hχ, hq, hv⟩ := hK₀_fac u' hu'
      refine ⟨e_u, q_u, he, hfac, hχ, ?_, hv⟩
      cases isDual
      · exact carayolDualLevel_le K ω_D hq
      · exact hq
    obtain ⟨Aop, hA⟩ := hTI F hdeg D τ₀ hsplit hindef w k hw2 hw3 hpar 𝒪 K hKo d w₁ hw₁ φ₁ hφ₁
      f_D hf hf0 ω_D hω χ_base hχ_cm hχ_conj hχ_ω hext isDual K₀ hK₀o hK₀neat hK₀_iw hK₀_fac'
      a_T a_S haT haS gen hgen
    have hfin (b : carayolCauchyIdx w τ₀) : Module.Finite ℂ (IndefGPrimeForms D τ₀ hsplit d
        (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
          else carayolCauchyWeight w τ₀ b.1)
        (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) (carayolProIwahoriLevel w₁ φ₁ K₀)) :=
      finiteDimensional_indefGPrimeForms D τ₀ hdeg hindef hsplit 𝒪
        (by cases isDual <;> simpa [carayolDualWeight, carayolCauchyWeight] using hw2 τ₀)
        _ hK'o hK'neat
    have hreal (S_words : Finset (List σ)) (c_w : List σ → ℂ)
        (h1 : ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1) (m : ℕ) (hm : 1 ≤ m) :
        ∃ (E_dat : CarayolEllipticOrbitDatumE F d w) (hτ : E_dat.τ₀ = τ₀) (c : ℂ), c ≠ 0 ∧
          (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
            Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) ∧
          ∀ b : carayolCauchyIdx w τ₀,
            (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
              else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
            c * LinearMap.trace ℂ _ ((Aop S_words c_w b) ^ m) := by
      obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, -, -, hint,
        -, hinjC, hsurjC, hpt, htr, hE, hW, hP⟩ := ((hA S_words c_w h1).2 m hm)
      refine ⟨E_dat, hτ, 1, one_ne_zero, fun α ↦ ?_, fun b ↦ (htr b).trans (one_mul _).symm⟩
      obtain ⟨I, hI₀, C, hfinC, 𝒪', α_pel, Q, b', hCK', hCι, hCact, hCρ, hCΛ, hc, hu', hdeep,
        hβ, hΨ_hol, hΨ_imm⟩ := h_cov eig rfl S_words c_w I_b a_b h_b hint N_glob hN α
      exact realizationE_of_eqI₀ hindef E_dat hD hτ eig S_words c_w I_b a_b h_b N_glob hN α
        I (fun _ ↦ Fintype.ofFinite _) hI₀ C hfinC hCK' hCι hCact hCρ 𝒪' α_pel Q b' hCΛ
        hc hu' hdeep hβ hW hP hE comp orb C_geom hC hinjC hsurjC hpt hΨ_hol hΨ_imm
    cases isDual
    · exact carayol_jump_top_ne_zero_of_trace_match_eps hw2 τ₀ eig _ Aop
        (fun S c h1 ↦ (hA S c h1).1) hreal
    · exact carayol_jump_zero_ne_zero_of_trace_match_eps hw2 τ₀ eig _ Aop
        (fun S c h1 ↦ (hA S c h1).1) hreal
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact hjump true
  · exact hjump false

end Lib.HilbertGalois.Carayol
