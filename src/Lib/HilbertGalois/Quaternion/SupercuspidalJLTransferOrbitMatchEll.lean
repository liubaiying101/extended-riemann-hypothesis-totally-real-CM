module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferEmbed
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchEllBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchKappa
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAlign
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv2
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfDef
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfDefBase
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfIndef
import Lib.Speed

/-!
# Elliptic orbital matching (`orbital_indef_eq_neg_def`)

Matches the indefinite elliptic orbital sum of `indefTestFn iso φ_away (c_div • f_Div)` to
minus the definite elliptic orbital sum of `defTestFn φ_away (c_idemp • f_GL2)` for matching
`δ' ↔ δ`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Elliptic orbital matching** `D_{v₀} ↔ D_∞`. -/
theorem orbital_indef_eq_neg_def
    (hF : 2 ≤ Module.finrank ℚ F)
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram : D_v₀.ramFinPlaces = {v₀})
    (𝒪₀ : D_v₀.QuatOrder)
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (S : Finset (New.FinPlace F))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
    (hpair : IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div)
    (hm : quatNeatDepth v₀ ≤ m)
    (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D_inf.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D_inf.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (_hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits) (hell : IsEllipticAtPlace D_inf v₀ δ)
    {δ' : D_v₀.Carrierˣ} (hδ' : IsIndefElliptic D_v₀ τ₀ δ')
    (htr : D_inf.trd δ.val = D_v₀.trd δ'.val) (hnrd : D_inf.nrd δ.val = D_v₀.nrd δ'.val) :
    ∑' q : Quotient (quatEllDoubleCosetSetoid D_v₀ (indefLevelSubgroup iso 𝒪₀ m) δ'),
        ((quatEllStabCard D_v₀ (indefLevelSubgroup iso 𝒪₀ m) δ' q.out : ℂ)⁻¹) *
          indefTestFn iso φ_away (sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp • f_Div)
            (q.out⁻¹ * D_v₀.diagEmb δ' * q.out) =
      -∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ),
        ((quatEllStabCard D_inf K₀ δ q.out : ℂ)⁻¹) *
          defTestFn D_inf v₀ (φ_inf v₀) φ_away (c_idemp • f_GL2)
            (q.out⁻¹ * D_inf.diagEmb δ * q.out) := by
  let c_div := sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp
  let _ := finite_localIntGL_quot_localCongruence v₀ m
  obtain ⟨_, _, hfin_Q₂⟩ := isOpen_and_isCompact_divCongruence D_v₀ 𝒪₀ v₀ m
  let _ : Finite (divOrderUnits D_v₀ 𝒪₀ v₀ ⧸ (divCongruence D_v₀ 𝒪₀ v₀ m).subgroupOf _) := hfin_Q₂
  have hunf_def := orbital_def_elliptic_unfold D_inf hdef v₀ φ_inf m hm K' K₀ hK'_open hK'_cpt
    hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀ (c_idemp • f_GL2)
    (fun g hg ↦ hpair.supp_gl2 g fun h0 ↦ hg (by simp [h0]))
    (fun u hu g ↦ ⟨congrArg (c_idemp * ·) (hpair.biinv_gl2 u hu g).1,
      congrArg (c_idemp * ·) (hpair.biinv_gl2 u hu g).2⟩)
    (fun k hk g ↦ congrArg (c_idemp * ·) (hpair.conj_gl2 k hk g))
    φ_away haway_l haway_r haway_fin hnc hell
  have hunf_indef := orbital_indef_elliptic_unfold hF τ₀ v₀ D_inf D_v₀ hsplit₀ hcurve hram
    φ_inf φ_indef S K₀ hK₀_open hK₀_cpt _hmax 𝒪₀ halign iso m hm (c_div • f_Div)
    (fun x hx ↦ hpair.supp_div x fun h0 ↦ hx (by simp [h0]))
    (fun u hu x ↦ ⟨congrArg (c_div * ·) (hpair.biinv_div u hu x).1,
      congrArg (c_div * ·) (hpair.biinv_div u hu x).2⟩)
    (fun k hk x ↦ congrArg (c_div * ·) (hpair.conj_div k hk x))
    φ_away haway_l haway_r haway_fin hδ'
  have hnc' : δ' ∉ D_v₀.centerUnits := by
    rintro ⟨a, rfl⟩; dsimp [IsIndefElliptic] at hδ'
    rw [show D_v₀.trd (D_v₀.centerUnitsHom a).val = 2 * (a : F) by
        simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
      show D_v₀.nrd (D_v₀.centerUnitsHom a).val = (a : F) ^ 2 by
        simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
      map_mul, map_ofNat, map_pow] at hδ'
    linarith [sq_nonneg (realEmb τ₀ (a : F))]
  have hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀ := by
    have hmem : v₀ ∈ D_v₀.ramFinPlaces := by rw [hram]; exact Set.mem_singleton v₀
    exact hmem
  have hsplit_v₀ : ∀ w : New.FinPlace F, w ≠ v₀ → D_v₀.IsSplitAtFinPlace w := by
    intro w hw; by_contra hnot
    have hmem : w ∈ ({v₀} : Set (New.FinPlace F)) := hram ▸ (hnot : w ∈ D_v₀.ramFinPlaces)
    exact hw (Set.mem_singleton_iff.mp hmem)
  obtain ⟨htr_γ, hnrd_γ⟩ := locEmbGL_trace_det D_inf v₀ (φ_inf v₀) δ
  obtain ⟨htr_δ', hnrd_δ'⟩ := locEmbDiv_trd_nrd D_v₀ v₀ δ'
  have htr_loc : Matrix.trace (locEmbGL D_inf v₀ (φ_inf v₀) δ).val =
      quatTrd (locEmbDiv D_v₀ v₀ δ').val := by
    rw [htr_γ, htr_δ', htr]
  have hnrd_loc : ((locEmbGL D_inf v₀ (φ_inf v₀) δ).det : New.LocField v₀) =
      quatNrd (locEmbDiv D_v₀ v₀ δ').val := by
    rw [hnrd_γ, hnrd_δ', hnrd]
  have hell_γ : ∀ r₁ r₂ : New.LocField v₀,
      ¬ (Matrix.trace (locEmbGL D_inf v₀ (φ_inf v₀) δ).val = r₁ + r₂ ∧
        ((locEmbGL D_inf v₀ (φ_inf v₀) δ).det : New.LocField v₀) = r₁ * r₂) :=
    fun r₁ r₂ ⟨ht, hd⟩ ↦ hell r₁ r₂ ⟨htr_γ ▸ ht, hnrd_γ ▸ hd⟩
  have hloc_match :
      localDivTreeOrbitalFn D_v₀ 𝒪₀ v₀ (c_div • f_Div) (locEmbDiv D_v₀ v₀ δ') =
        -(c_div / c_idemp) * localGL2TreeOrbitalFn v₀ (c_idemp • f_GL2) (locEmbGL D_inf v₀ (φ_inf v₀) δ) := by
    have hel := hpair.ell_match (locEmbGL D_inf v₀ (φ_inf v₀) δ) (locEmbDiv D_v₀ v₀ δ') hell_γ
      htr_loc.symm hnrd_loc.symm
    have h1 : localDivTreeOrbitalFn D_v₀ 𝒪₀ v₀ (c_div • f_Div) (locEmbDiv D_v₀ v₀ δ') =
        c_div * localDivTreeOrbitalFn D_v₀ 𝒪₀ v₀ f_Div (locEmbDiv D_v₀ v₀ δ') := by
      simp only [localDivTreeOrbitalFn, Pi.smul_apply, smul_eq_mul]; exact tsum_mul_left
    have h2 : localGL2TreeOrbitalFn v₀ (c_idemp • f_GL2) (locEmbGL D_inf v₀ (φ_inf v₀) δ) =
        c_idemp * localGL2TreeOrbitalFn v₀ f_GL2 (locEmbGL D_inf v₀ (φ_inf v₀) δ) := by
      simp only [localGL2TreeOrbitalFn, Pi.smul_apply, smul_eq_mul]; exact tsum_mul_left
    rw [h1, h2, hel]
    have hc : c_idemp ≠ 0 := hpair.c_ne_zero
    field_simp [hc]
  obtain ⟨h₀, hconj⟩ := exists_away_conj_of_matching_trd_nrd D_inf D_v₀ hdef v₀ hsplit_v₀
    φ_inf φ_indef S K₀ iso hnc hnc' htr hnrd
  have hconj' : ∀ t : elemCentralizer δ,
      h₀⁻¹ * awayEmb D_v₀ v₀ (quatCentralizerIso hnc hnc' htr hnrd t).1 * h₀ =
        iso.toMulEquiv (awayEmb D_inf v₀ t.1) := fun t ↦ (hconj t).symm
  let K₁ := K_away_inf D_inf v₀ K₀
  let K₁' := indefAwaySubgroup iso
  let ι₁ := awayEmb D_inf v₀
  let ι₁' := awayEmb D_v₀ v₀
  have he_rel := elliptic_away_rel iso hnc hnc' htr hnrd h₀ hconj'
  let ψ := quatCentralizerIso hnc hnc' htr hnrd
  let e_away : Quotient (sjlDoubleCoset ι₁ K₁ (elemCentralizer δ)) ≃
      Quotient (sjlDoubleCoset ι₁' K₁' (elemCentralizer δ')) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (h₀ * iso.toMulEquiv g)) fun _ _ h ↦
        Quotient.sound ((he_rel _ _).mp h)
      invFun := Quotient.lift (fun g' ↦ Quotient.mk _ (iso.toMulEquiv.symm (h₀⁻¹ * g'))) fun a b h ↦
        Quotient.sound ((he_rel _ _).mpr (by
          simpa [map_mul, MulEquiv.apply_symm_apply, mul_inv_cancel_left] using h))
      left_inv q := Quotient.inductionOn q fun g ↦ by
        dsimp; rw [inv_mul_cancel_left, iso.toMulEquiv.symm_apply_apply]
      right_inv q := Quotient.inductionOn q fun g' ↦ by
        dsimp; rw [iso.toMulEquiv.apply_symm_apply, mul_inv_cancel_left] }
  let e_loc := localCentralizerIso (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
    (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
  have hsum_away :
      (∑' p₁' : Quotient (sjlDoubleCoset ι₁' K₁' (elemCentralizer δ')),
          φ_away (iso.toMulEquiv.symm (p₁'.out⁻¹ * ι₁' δ' * p₁'.out)) *
            sjlKappa (divCent D_v₀ v₀ δ') (Subgroup.center (D_v₀.atFinPlace v₀)ˣ)
              (divOrderUnits D_v₀ 𝒪₀ v₀)
              (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
                (sjlStab ι₁' K₁' (elemCentralizer δ') p₁'.out))
              (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
                (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)))) =
        ∑' p₁ : Quotient (sjlDoubleCoset ι₁ K₁ (elemCentralizer δ)),
          φ_away (p₁.out⁻¹ * ι₁ δ * p₁.out) *
            sjlKappa (glCent D_inf v₀ (φ_inf v₀) δ)
              (Subgroup.center (GL (Fin 2) (New.LocField v₀))) (New.localIntGL (Fin 2) v₀)
              (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
                (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out))
              (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
                (D_inf.centerUnitsIn K₀)) := by
    rw [← Equiv.tsum_eq e_away]
    refine tsum_congr fun p₁ ↦ ?_
    have hmk : e_away p₁ = Quotient.mk _ (h₀ * iso.toMulEquiv p₁.out) := by
      conv_lhs => rw [← Quotient.out_eq p₁]
      rfl
    obtain ⟨hφ_eq, hL_eq, hZ_eq_map, hZ_loc_eq, hZloc_inf, hZL, hZU1, hZU2⟩ :=
      elliptic_away_term_data D_inf D_v₀ v₀ φ_inf φ_indef S 𝒪₀ m K' K₀ hK₀_le hK'_away hK₀_char
        hmax_v₀ iso φ_away haway_l haway_r hnc hnc' htr hnrd htr_loc hnrd_loc h₀ hconj' p₁ (e_away p₁) hmk
    have hK₁_open : IsOpen (K₁ : Set (quatAwaySubgroup D_inf v₀)) := hK₀_open.preimage continuous_subtypeVal
    have hKai_open : IsOpen (K₁' : Set (quatAwaySubgroup D_v₀ v₀)) := by
      have hpre : (K₁' : Set (quatAwaySubgroup D_v₀ v₀)) = iso.toMulEquiv.symm ⁻¹' (K₁ : Set _) := by
        ext a; exact ⟨fun ⟨x, hx, hxa⟩ ↦ by
            have hxa' : a = iso.toMulEquiv x := hxa.symm
            change iso.toMulEquiv.symm a ∈ K₁
            rw [hxa', iso.toMulEquiv.symm_apply_apply]; exact hx,
          fun ha ↦ ⟨iso.toMulEquiv.symm a, ha, iso.toMulEquiv.apply_symm_apply a⟩⟩
      rw [hpre]
      exact hK₁_open.preimage (isHomeomorph_symm iso.isHomeomorph).continuous
    have _ : Finite (glCent D_inf v₀ (φ_inf v₀) δ ⧸
        (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
          (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out) ⊔
          sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1)) :=
      finGL_LU D_inf v₀ (φ_inf v₀) K₁ hK₁_open hnc hell p₁.out 1
    have _ : Finite (divCent D_v₀ v₀ δ' ⧸
        (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
          (sjlStab ι₁' K₁' (elemCentralizer δ') (e_away p₁).out) ⊔
          sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1)) :=
      finDiv_LU D_v₀ 𝒪₀ v₀ hram_v₀ K₁' hKai_open hnc' (e_away p₁).out 1
    have _ : Finite ((sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
          (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out) ⊓
          sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1 : Subgroup _) ⧸
        (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
          (D_inf.centerUnitsIn K₀)).subgroupOf _) := by
      let U₁ := sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1
      let L₁ := sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out)
      let Z₁ := sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀)
      let hpt₁ : ∀ x : ↥(L₁ ⊓ U₁), x.1.1 ∈ New.localIntGL (Fin 2) v₀ := fun x ↦ by
        have hx2 : x.1 ∈ sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1 := x.2.2
        change x.1.1 ∈ (New.localIntGL (Fin 2) v₀).map
          (MulAut.conj (1 : GL (Fin 2) (New.LocField v₀))).toMonoidHom at hx2
        simpa using hx2
      let ψ_fin : ↥(L₁ ⊓ U₁) ⧸ Z₁.subgroupOf (L₁ ⊓ U₁) →
          New.localIntGL (Fin 2) v₀ ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀) :=
        Quotient.lift (fun x ↦ QuotientGroup.mk ⟨x.1.1, hpt₁ x⟩) fun a b hab ↦
          QuotientGroup.eq.mpr <| by
            obtain ⟨z, hz, hza⟩ := QuotientGroup.leftRel_apply.mp hab
            change (glCent D_inf v₀ (φ_inf v₀) δ).subtype ((L₁ ⊓ U₁).subtype (a⁻¹ * b)) ∈
              New.localCongruence (Fin 2) v₀ m
            rw [← hza]
            exact ((mem_K₀_iff_product D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ _).mp hz.2).2
      refine Finite.of_injective ψ_fin fun a b h ↦ ?_
      induction a using Quotient.inductionOn' with | h x =>
      induction b using Quotient.inductionOn' with | h y =>
      change (QuotientGroup.mk ⟨x.1.1, hpt₁ x⟩ : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) =
        QuotientGroup.mk ⟨y.1.1, hpt₁ y⟩ at h
      have hcong := QuotientGroup.eq.mp h
      change (x.1⁻¹ * y.1).1 ∈ New.localCongruence (Fin 2) v₀ m at hcong
      obtain ⟨t, ht, htx⟩ := (L₁.mul_mem (L₁.inv_mem x.2.1) y.2.1)
      have hstab : t ∈ sjlStab ((awayEmb D_inf v₀).prod (locEmbGL D_inf v₀ (φ_inf v₀)))
          ((K₁).prod (New.localCongruence (Fin 2) v₀ m)) (elemCentralizer δ) (p₁.out, 1) := by
        have ht' := (mem_sjlStab_iff ι₁ K₁ (elemCentralizer δ) p₁.out t).mp ht
        refine (mem_sjlStab_iff _ _ _ _ _).mpr ⟨ht'.1, ht'.2, ?_⟩
        change 1⁻¹ * locEmbGL D_inf v₀ (φ_inf v₀) t * 1 ∈ New.localCongruence (Fin 2) v₀ m
        rw [inv_one, one_mul, mul_one, htx]; exact hcong
      rw [def_sjlStab_eq_centerUnitsIn D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hneat hK'_away hK₀_char hmax_v₀ δ] at hstab
      exact QuotientGroup.eq.mpr ⟨t, hstab, htx⟩
    have _ : Finite ((sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
          (sjlStab ι₁' K₁' (elemCentralizer δ') (e_away p₁).out) ⊓
          sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1 : Subgroup _) ⧸
        (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
          (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m))).subgroupOf _) := by
      let U₂ := sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1
      let L₂ := sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (sjlStab ι₁' K₁' (elemCentralizer δ') (e_away p₁).out)
      let Z₂ := sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m))
      let hpt₂ : ∀ x : ↥(L₂ ⊓ U₂), x.1.1 ∈ divOrderUnits D_v₀ 𝒪₀ v₀ := fun x ↦ by
        have hx2 : x.1 ∈ sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1 := x.2.2
        change x.1.1 ∈ (divOrderUnits D_v₀ 𝒪₀ v₀).map
          (MulAut.conj (1 : (D_v₀.atFinPlace v₀)ˣ)).toMonoidHom at hx2
        simpa using hx2
      let ψ_fin : ↥(L₂ ⊓ U₂) ⧸ Z₂.subgroupOf (L₂ ⊓ U₂) →
          divOrderUnits D_v₀ 𝒪₀ v₀ ⧸ (divCongruence D_v₀ 𝒪₀ v₀ m).subgroupOf (divOrderUnits D_v₀ 𝒪₀ v₀) :=
        Quotient.lift (fun x ↦ QuotientGroup.mk ⟨x.1.1, hpt₂ x⟩) fun a b hab ↦
          QuotientGroup.eq.mpr <| by
            obtain ⟨z, hz, hza⟩ := QuotientGroup.leftRel_apply.mp hab
            change (divCent D_v₀ v₀ δ').subtype ((L₂ ⊓ U₂).subtype (a⁻¹ * b)) ∈ divCongruence D_v₀ 𝒪₀ v₀ m
            rw [← hza]
            exact hz.2.2
      refine Finite.of_injective ψ_fin fun a b h ↦ ?_
      induction a using Quotient.inductionOn' with | h x =>
      induction b using Quotient.inductionOn' with | h y =>
      change (QuotientGroup.mk ⟨x.1.1, hpt₂ x⟩ : divOrderUnits D_v₀ 𝒪₀ v₀ ⧸
          (divCongruence D_v₀ 𝒪₀ v₀ m).subgroupOf (divOrderUnits D_v₀ 𝒪₀ v₀)) =
        QuotientGroup.mk ⟨y.1.1, hpt₂ y⟩ at h
      have hcong := QuotientGroup.eq.mp h
      change (x.1⁻¹ * y.1).1 ∈ divCongruence D_v₀ 𝒪₀ v₀ m at hcong
      obtain ⟨t', ht', htx'⟩ := (L₂.mul_mem (L₂.inv_mem x.2.1) y.2.1)
      have hstab : t' ∈ sjlStab ((awayEmb D_v₀ v₀).prod (locEmbDiv D_v₀ v₀))
          (K₁'.prod (divCongruence D_v₀ 𝒪₀ v₀ m)) (elemCentralizer δ') ((e_away p₁).out, 1) := by
        have ht'' := (mem_sjlStab_iff ι₁' K₁' (elemCentralizer δ') (e_away p₁).out t').mp ht'
        refine (mem_sjlStab_iff _ _ _ _ _).mpr ⟨ht''.1, ht''.2, ?_⟩
        change 1⁻¹ * locEmbDiv D_v₀ v₀ t' * 1 ∈ divCongruence D_v₀ 𝒪₀ v₀ m
        rw [inv_one, one_mul, mul_one, htx']; exact hcong
      rw [indef_sjlStab_eq_centerUnitsIn hF τ₀ v₀ D_inf D_v₀ hcurve φ_inf φ_indef S K₀ _hmax
        𝒪₀ halign iso hm hδ'] at hstab
      exact QuotientGroup.eq.mpr ⟨t', hstab, htx'⟩
    have hcomm_U := finite_U_comm_localCentralizerIso 𝒪₀ (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
      (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
    have _ := hcomm_U.1
    have _ := hcomm_U.2
    have _ : Finite (glCent D_inf v₀ (φ_inf v₀) δ ⧸
        sjlU (glCent D_inf v₀ (φ_inf v₀) δ)
          (Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀) 1) :=
      finGL_H v₀ hell_γ 1
    have _ : Finite (divCent D_v₀ v₀ δ' ⧸
        sjlU (divCent D_v₀ v₀ δ')
          (Subgroup.center (D_v₀.atFinPlace v₀)ˣ ⊔ divOrderUnits D_v₀ 𝒪₀ v₀) 1) :=
      finDiv_H D_v₀ 𝒪₀ v₀ hram_v₀ _ 1
    have hk_eq := sjlKappa_eq_of_localIso
      (glCent D_inf v₀ (φ_inf v₀) δ) (Subgroup.center (GL (Fin 2) (New.LocField v₀)))
      (New.localIntGL (Fin 2) v₀)
      (matCentralizerCommGroup (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)).mul_comm
      le_rfl (Subgroup.center_le_centralizer _)
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out))
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀))
      (divCent D_v₀ v₀ δ') (Subgroup.center (D_v₀.atFinPlace v₀)ˣ) (divOrderUnits D_v₀ 𝒪₀ v₀)
      le_rfl (Subgroup.center_le_centralizer _)
      (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (sjlStab ι₁' K₁' (elemCentralizer δ') (e_away p₁).out))
      (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)))
      e_loc hZ_loc_eq hL_eq hZ_eq_map hZL hZU1 hZU2 hZloc_inf
    rw [hφ_eq, hk_eq]
  rw [hunf_indef, hunf_def, hloc_match, hsum_away]
  have hndiv : (Nat.card (divOrderUnits D_v₀ 𝒪₀ v₀ ⧸
      (divCongruence D_v₀ 𝒪₀ v₀ m).subgroupOf (divOrderUnits D_v₀ 𝒪₀ v₀)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : c_idemp ≠ 0 := hpair.c_ne_zero
  dsimp only [c_div, sjlDivConst]
  field_simp [hndiv, hc]
  ring

end Lib.HilbertGalois.SJL
