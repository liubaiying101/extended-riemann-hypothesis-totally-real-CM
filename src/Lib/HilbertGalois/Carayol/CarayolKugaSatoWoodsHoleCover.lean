module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChart
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoWoodsHoleReal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartFinish
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartMatch
import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberIdx
import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSumMatch
import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSumOrbit

/-!
# `CarayolWoodsHoleRealizationE` from a Canonical Galois Cover (`CarayolKugaSatoWoodsHoleCover`)

`carayol_woodsHoleRealizationE_of_galoisCover` discharges every orbit-level hypothesis of
`carayol_woodsHoleRealizationE_of_orbitCover` (`hW`, `hzJ`, `hzJ_uniq`, `hsurj`, `hinj`, `hidx`,
`hwt`, `hchart`) for an orbit cover `C` of `I.W'` over the `G'` Shimura curve of `E_dat.D_q`
whose action, fiber maps and period lattices are the canonical ones (`carayolSimilActUHP`,
`carayolCanonRightMul`, `carayolCanonPeriodLattice`). The remaining inputs are:

* geometry: the Galois input `I`, the cover `C` with its legs `hc`, `hu` (fiber map `CM(cM)`,
  `cM i = 2 * N_glob ^ 2 * α i`), `hdeep`, and holomorphy / immersivity of the moduli chart;
* analysis (`G'` orbit contract): `(E)` `E_dat.e₀ = Classical.choice …`, `(W)` right-invariance of
  the Hecke weight, `(P)` left-`K'`-stability of the Hecke support, and the contract clauses
  (`hinjC`, `hsurjC`, `ε j • ι(γ_pt j) = N_glob ^ 2 • o⁻¹`, the weight identity).

`carayol_woodsHoleRealizationE_of_galoisCover_cast` is the same statement for a cover over an
external `(D, τ₀)` with `E_dat.D_q = D`, `E_dat.τ₀ = τ₀` and `(E)` as a heterogeneous equality.
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Lib.HilbertGalois.Carayol

section GaloisCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
  {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
  {G : CarayolGoodReductionDatum F (cmCompositum F d) R} {w : QuatWeight F} {σ : Type}
  {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]

/-- **Woods Hole realization from a canonical Galois cover.** For an orbit cover `C` of `I.W'`
with canonical action / fiber maps / lattices, legs with fiber map `CM(2 * N_glob ^ 2 * α i)`,
and the `G'` orbit contract data `(comp, orb)` of `E_dat` with `(E)`, `(W)`, `(P)`, the datum
`E_dat` is realized on `A^ν`. -/
theorem carayol_woodsHoleRealizationE_of_galoisCover (E_dat : CarayolEllipticOrbitDatumE F d w)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (I : CarayolKugaSatoGaloisInput G (kugaSatoExp w) eig S_words c_w)
    (C : CarayolOrbitCover (carayolSimilRatPos E_dat.D_q d) (carayolSimilAdelic E_dat.D_q d)
      UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (kugaSatoExp w))
    [Finite (C.K' ⧸ C.N.subgroupOf C.K')]
    (hCι : ∀ γ, C.ι γ = carayolSimilRatPosToAdelic γ)
    (hCact : ∀ γ z, C.act γ z = carayolSimilActUHP E_dat.τ₀ E_dat.hindef.1 γ z)
    (hCρ : ∀ γ z v, C.ρ γ z v = carayolCanonRightMul E_dat.hindef E_dat.hindef.1 d γ z v)
    (𝒪' : E_dat.D_q.QuatOrder) (α_pel : (carayolAlg E_dat.D_q (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ)
    (hCΛ : ∀ g z, C.Λ g z =
      (carayolCanonPeriodLattice E_dat.hindef 𝒪' d α_pel Q b g z).toAddSubgroup)
    (N_glob : ℕ) (hN : 0 < N_glob) (cM : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (hcM : ∀ i, (cM i : cmCompositum F d) =
      2 * (N_glob : cmCompositum F d) ^ 2 * (α i : cmCompositum F d))
    (h : I.I₀ → carayolSimilAdelic E_dat.D_q d)
    (hc : ∀ a, (C.pt a).down ≫ I.c_leg = C.dat a)
    (hu : ∀ q a, (C.pt a).down ≫ I.u q =
      C.dat (a.1, a.2.1 * h q, fun i ↦ carayolCMActionLin E_dat.τ₀ d a.1 (cM i) (a.2.2 i)))
    (hdeep : ∀ q ∈ I.β.support, ∀ n ∈ C.N, (h q)⁻¹ * n * h q ∈ C.K')
    (I_pk : Finset I.I₀) (a_pk : I.I₀ → ℂ)
    (hβ : ∀ q, I.β q = if q ∈ I_pk then a_pk q else 0)
    (hW : ∀ x, ∀ u ∈ C.K', gPrimeHeckeWeight E_dat.D_q C.K' I_pk a_pk h (x * u) =
      gPrimeHeckeWeight E_dat.D_q C.K' I_pk a_pk h x)
    (hP : ∀ u ∈ C.K', ∀ q ∈ I_pk, a_pk q ≠ 0 →
      ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h q')⁻¹ * u * h q ∈ C.K')
    (hE : E_dat.e₀ = Classical.choice E_dat.hindef.1)
    (comp : E_dat.J → G'CurveComponents E_dat.D_q d C.K')
    (orb : ∀ j : E_dat.J, G'ConjOrbit E_dat.D_q C.K' (comp j).out)
    (C_geom : ℂ) (hCg : C_geom ≠ 0)
    (hinjC : ∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) →
      j₁ = j₂)
    (hsurjC : ∀ (c : G'CurveComponents E_dat.D_q d C.K') (o : G'ConjOrbit E_dat.D_q C.K' c.out),
      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP E_dat.τ₀ E_dat.hindef.1 o.out z₀ = z₀) →
      (∃ q ∈ I_pk, a_pk q ≠ 0 ∧
        c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h q ∈ C.K') →
      ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o)
    (hpt : ∀ j ∈ E_dat.J₀,
      (E_dat.ε j : cmCompositum F d) •
          quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val =
        ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
        C_geom * gPrimeHeckeWeight E_dat.D_q C.K' I_pk a_pk h
          ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out))
    (hΨ_hol : ∀ g (z₀ : UpperHalfPlane) m₀,
      New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀))
    (hΨ_imm : ∀ g (z₀ : UpperHalfPlane) m₀, New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀)) :
    Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α) := by
  have hNE : (N_glob : cmCompositum F d) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  have hq₀ (j : E_dat.J) : splitQuatToMat F d (Classical.choice E_dat.hindef.1)
      (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) =
      (E_dat.gℝ_pt j).val.map (algebraMap ℝ ℂ) := by
    rw [← hE]
    exact E_dat.hq₀_pt j
  have hfixiff (j : E_dat.J) (hj : j ∈ E_dat.J₀) (z : UpperHalfPlane) :
      C.act (orb j).out z = z ↔ z = UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j) := by
    rw [hCact]
    exact carayolSimilActUHP_fixed_iff_of_split E_dat.hindef (orb j).out hNE (hpt j hj).1
      (E_dat.hg_pt j) (E_dat.hell_pt j) (hq₀ j) z
  have hsupp (q : I.I₀) : q ∈ I.β.support ↔ q ∈ I_pk ∧ a_pk q ≠ 0 :=
    carayol_mem_support_iff_of_restrict I_pk a_pk I.β hβ q
  have hιeq : C.ι = carayolSimilRatPosToAdelic := MonoidHom.ext hCι
  have hcc (i : Fin (kugaSatoExp w)) (j : E_dat.J) :
      (cM i : cmCompositum F d) * (E_dat.ε j : cmCompositum F d) =
        ((2 * (α i * E_dat.ε j) : 𝓞 (cmCompositum F d)) : cmCompositum F d) *
          (N_glob : cmCompositum F d) ^ 2 := by
    have h2 : ((2 * (α i * E_dat.ε j) : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
        2 * ((α i : cmCompositum F d) * (E_dat.ε j : cmCompositum F d)) := rfl
    rw [h2, hcM i]
    ring
  have hu' : ∀ q a, (C.pt a).down ≫ I.u q = C.dat (a.1, a.2.1 * h q, fun i ↦
      (carayolCMActionLin E_dat.τ₀ d UpperHalfPlane.I (cM i)).toAddMonoidHom (a.2.2 i)) := by
    intro q a
    rw [hu q a]
    refine congrArg C.dat (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_)))
    change carayolCMActionLin E_dat.τ₀ d a.1 (cM i) (a.2.2 i) =
      carayolCMActionLin E_dat.τ₀ d UpperHalfPlane.I (cM i) (a.2.2 i)
    rw [carayolCMActionLin_indep a.1 UpperHalfPlane.I]
  refine carayol_woodsHoleRealizationE_of_orbitCover E_dat eig S_words c_w α I C
    (fun i ↦ (carayolCMActionLin E_dat.τ₀ d UpperHalfPlane.I (cM i)).toAddMonoidHom) h hc hu'
    hdeep (carayolAbstractHeckeWeight_right_mul_of_gPrime C.K' I_pk a_pk h I.β hβ hW)
    (fun j ↦ (comp j).out) (fun j ↦ (orb j).out)
    (fun j ↦ UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
    (fun j hj ↦ (hfixiff j hj _).mpr rfl) (fun j hj z hz ↦ (hfixiff j hj z).mp hz)
    ?_ ?_ ?_ C_geom hCg ?_ ?_
  · intro g z γ q hq hγz hk
    rw [hCact] at hγz
    rw [hιeq] at hk ⊢
    exact carayol_orbitDict_surj_of_contract E_dat.hindef.1 E_dat.J₀ comp orb I_pk a_pk h hP
      hsurjC g z γ q ((hsupp q).mp hq).1 ((hsupp q).mp hq).2 hγz hk
  · intro j hj j' hj' γ hγ hconj
    rw [hιeq] at hγ
    exact carayol_orbitDict_inj_of_contract E_dat.J₀ comp orb hinjC j hj j' hj' γ hγ hconj
  · intro j hj hm
    obtain ⟨q, -, κ, hκ, hmem⟩ := hm
    have hstab := fun i ↦ carayol_orbitCover_lattice_stable C
      (fun i ↦ (carayolCMActionLin E_dat.τ₀ d UpperHalfPlane.I (cM i)).toAddMonoidHom) h
      (fun q p ↦ p.down ≫ I.u q) hu' ((hfixiff j hj _).mpr rfl) hκ hmem i
    unfold CarayolEllipticOrbitDatumE.fiberIdx
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hstab_i := hstab i
    rw [hCΛ] at hstab_i ⊢
    have := carayolCanonPeriodLattice_isFullRank E_dat.hindef 𝒪' α_pel Q b (comp j).out
      (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
    exact carayol_relIndex_canon_eq E_dat.hindef (orb j).out hNE (hpt j hj).1 E_dat.e₀ hE
      (E_dat.hg_pt j) (E_dat.hell_pt j) (E_dat.hq₀_pt j) (hcc i j) _ _ _
      (fun v ↦ hCρ _ _ v)
      (fun v ↦ DFunLike.congr_fun (carayolCMActionLin_indep UpperHalfPlane.I _ (cM i)) v)
      hstab_i E_dat.𝒪 (E_dat.g₀_pt j) (E_dat.hγ_stab j)
  · intro j hj
    rw [carayolAbstractHeckeWeight_eq_gPrimeHeckeWeight C.K' I_pk a_pk h I.β hβ, hιeq]
    exact (hpt j hj).2
  · intro j hj y hy
    have hCΛ' : ∀ g z, C.Λ g z = (Submodule.span ℤ
        (carayolCanonPeriodMap d (Classical.choice E_dat.hindef.1) z ''
          ((carayolSelfDualFrameLat 𝒪' d α_pel Q b (carayolSignedFrameMulSimil
            (carayolSignedFrameOne E_dat.hindef d (Classical.choice E_dat.hindef.1)) g).x :
            Set (carayolAlg E_dat.D_q (cmCompositum F d)))))).toAddSubgroup := hCΛ
    exact carayol_exists_chart_of_orbitClass E_dat.hindef C hCact hCρ _ hCΛ' I.c_leg I.u h I.β
      cM hc hu (comp j).out (orb j).out E_dat.e₀ hE hNE (hpt j hj).1 (E_dat.hg_pt j) _
      ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
      (E_dat.hq₀_pt j) (α * fun _ ↦ E_dat.ε j) (fun i ↦ hcc i j) UpperHalfPlane.I
      (fun g m₀ ↦ hΨ_hol g _ m₀) (fun g m₀ ↦ hΨ_imm g _ m₀) y hy

/-- **Cast form** of `carayol_woodsHoleRealizationE_of_galoisCover` for a cover over an external
pair `(D, τ₀)` with `hD : E_dat.D_q = D`, `hτ : E_dat.τ₀ = τ₀`, the identification `(E)` as
`HEq E_dat.e₀ (Classical.choice hindef.1)`, and the contract relation transported along `hD`. -/
theorem carayol_woodsHoleRealizationE_of_galoisCover_cast {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (E_dat : CarayolEllipticOrbitDatumE F d w)
    (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (I : CarayolKugaSatoGaloisInput G (kugaSatoExp w) eig S_words c_w)
    (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
      UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (kugaSatoExp w))
    [Finite (C.K' ⧸ C.N.subgroupOf C.K')]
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
    (hdeep : ∀ q ∈ I.β.support, ∀ n ∈ C.N, (h q)⁻¹ * n * h q ∈ C.K')
    (I_pk : Finset I.I₀) (a_pk : I.I₀ → ℂ)
    (hβ : ∀ q, I.β q = if q ∈ I_pk then a_pk q else 0)
    (hW : ∀ x, ∀ u ∈ C.K', gPrimeHeckeWeight D C.K' I_pk a_pk h (x * u) =
      gPrimeHeckeWeight D C.K' I_pk a_pk h x)
    (hP : ∀ u ∈ C.K', ∀ q ∈ I_pk, a_pk q ≠ 0 →
      ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h q')⁻¹ * u * h q ∈ C.K')
    (hE : HEq E_dat.e₀ (Classical.choice hindef.1))
    (comp : E_dat.J → G'CurveComponents D d C.K')
    (orb : ∀ j : E_dat.J, G'ConjOrbit D C.K' (comp j).out)
    (C_geom : ℂ) (hCg : C_geom ≠ 0)
    (hinjC : ∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) →
      j₁ = j₂)
    (hsurjC : ∀ (c : G'CurveComponents D d C.K') (o : G'ConjOrbit D C.K' c.out),
      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hindef.1 o.out z₀ = z₀) →
      (∃ q ∈ I_pk, a_pk q ≠ 0 ∧
        c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h q ∈ C.K') →
      ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o)
    (hpt : ∀ j ∈ E_dat.J₀,
      (hD ▸ ((E_dat.ε j : cmCompositum F d) •
          quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
        ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
        C_geom * gPrimeHeckeWeight D C.K' I_pk a_pk h
          ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out))
    (hΨ_hol : ∀ g (z₀ : UpperHalfPlane) m₀,
      New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀))
    (hΨ_imm : ∀ g (z₀ : UpperHalfPlane) m₀, New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀)) :
    Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α) := by
  subst hD
  subst hτ
  exact carayol_woodsHoleRealizationE_of_galoisCover E_dat eig S_words c_w α I C hCι hCact hCρ
    𝒪' α_pel Q b hCΛ N_glob hN cM hcM h hc hu hdeep I_pk a_pk hβ hW hP (eq_of_heq hE) comp orb
    C_geom hCg hinjC hsurjC hpt hΨ_hol hΨ_imm

end GaloisCover

end Lib.HilbertGalois.Carayol
