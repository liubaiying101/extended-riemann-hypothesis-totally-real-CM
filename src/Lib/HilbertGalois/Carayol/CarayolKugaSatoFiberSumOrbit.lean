module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift

/-!
# Elliptic Orbit Dictionary from the `G'` Orbit Contract (`CarayolKugaSatoFiberSumOrbit`)

Discharges the abstract hypotheses `hsurj` / `hinj` of `carayol_exists_cls_fiberSum` for the
concrete groups `Γ = carayolSimilRatPos D d`, `G = carayolSimilAdelic D d` from the surjectivity
and injectivity clauses of `CarayolGPrimeOrbitContract`, with representatives
`cJ j = (comp j).out`, `oJ j = (orb j).out`:

* `carayol_orbitDict_surj_of_contract`: every fixer `γ` of `z ∈ ℍ` realizing a coincidence
  `γ g h_q k = g` is, up to `G'(ℚ)⁺`-conjugation and `K'`-translation, the representative of some
  `j ∈ J₀`, provided the support of the Hecke kernel is left-`K'`-stable (`hP`).
* `carayol_orbitDict_inj_of_contract`: conjugate representatives in the same `K'`-component
  have the same index `j`.
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section OrbitDict

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {K' : Subgroup (carayolSimilAdelic D d)}

private lemma conj_coincidence' {G : Type*} [Group G] {a e p s k : G}
    (hg : a * (e * p * s) * k = e * p) : e⁻¹ * a * e * (p * s) * k = p := by
  have ha : a = e * p * k⁻¹ * (e * p * s)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact hg
  rw [ha]; group

private lemma mem_of_coincidence' {G : Type*} [Group G] {a p κ s k : G}
    (hg : a * (p * κ * s) * k = p * κ) : p⁻¹ * a * p * κ * s = κ * k⁻¹ := by
  have ha : a = p * κ * k⁻¹ * (p * κ * s)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact hg
  rw [ha]; group

private lemma out_eq_of_heq {J : Type} (comp : J → G'CurveComponents D d K')
    (orb : ∀ j : J, G'ConjOrbit D K' (comp j).out) (j : J) (c : G'CurveComponents D d K')
    (o : G'ConjOrbit D K' c.out) (hc : comp j = c) (ho : HEq (orb j) o) :
    (comp j).out = c.out ∧ (orb j).out = o.out := by
  subst hc
  exact ⟨rfl, congrArg Quotient.out (eq_of_heq ho)⟩

private lemma heq_of_conj (c c' : G'CurveComponents D d K') (hcc : c = c')
    (o : G'ConjOrbit D K' c.out) (o' : G'ConjOrbit D K' c'.out) (γ : carayolSimilRatPos D d)
    (hγ : c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out ∈ K')
    (hconj : γ * o.out * γ⁻¹ = o'.out) : HEq o o' := by
  subst hcc
  refine heq_of_eq ?_
  rw [← Quotient.out_eq o, ← Quotient.out_eq o']
  refine (Quotient.sound ?_).symm
  exact MulAction.mem_orbit_iff.mpr ⟨⟨⟨γ, hγ⟩⟩, hconj⟩

/-- **Orbit dictionary, surjectivity**: from the surjectivity clause of the `G'` orbit contract
and left-`K'`-stability of the Hecke support, every coincidence `γ g h_q k = g` with `γ` fixing
`z` comes from some `j ∈ J₀` up to conjugation by `δ ∈ G'(ℚ)⁺` and translation by `κ ∈ K'`. -/
theorem carayol_orbitDict_surj_of_contract {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {J I : Type} (J₀ : Finset J)
    (comp : J → G'CurveComponents D d K') (orb : ∀ j : J, G'ConjOrbit D K' (comp j).out)
    (I_pk : Finset I) (a_pk : I → ℂ) (h_pk : I → carayolSimilAdelic D d)
    (hP : ∀ u ∈ K', ∀ q ∈ I_pk, a_pk q ≠ 0 →
      ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h_pk q')⁻¹ * u * h_pk q ∈ K')
    (hsurj : ∀ (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' c.out),
      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) →
      (∃ q ∈ I_pk, a_pk q ≠ 0 ∧
        c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q ∈ K') →
      ∃ j ∈ J₀, comp j = c ∧ HEq (orb j) o)
    (g : carayolSimilAdelic D d) (z : UpperHalfPlane) (γ : carayolSimilRatPos D d) (q : I)
    (hq : q ∈ I_pk) (haq : a_pk q ≠ 0) (hγz : carayolSimilActUHP τ₀ hsplit γ z = z)
    (hk : ∃ k ∈ K', carayolSimilRatPosToAdelic γ * (g * h_pk q) * k = g) :
    ∃ j ∈ J₀, ∃ δ : carayolSimilRatPos D d, ∃ κ ∈ K',
      g = carayolSimilRatPosToAdelic δ * ((comp j).out * κ) ∧ δ⁻¹ * γ * δ = (orb j).out := by
  obtain ⟨k, hkK, hg⟩ := hk
  let c : G'CurveComponents D d K' := Quotient.mk (gPrimeCurveSetoid D d K') g
  obtain ⟨γ₀, k₀, hg₀⟩ := Quotient.exact (Quotient.out_eq c)
  let o : G'ConjOrbit D K' c.out := Quotient.mk _ (γ₀⁻¹ * γ * γ₀)
  have hmem : o.out ∈ MulAction.orbit (G'ConjAct D K' c.out) (γ₀⁻¹ * γ * γ₀) :=
    Quotient.exact (Quotient.out_eq o)
  obtain ⟨η, hη⟩ := MulAction.mem_orbit_iff.mp hmem
  have hη' : η.val.1 * (γ₀⁻¹ * γ * γ₀) * η.val.1⁻¹ = o.out := hη
  have hηK : c.out⁻¹ * carayolSimilRatPosToAdelic η.val.1 * c.out ∈ K' := η.val.2
  have hδ : (γ₀ * η.val.1⁻¹)⁻¹ * γ * (γ₀ * η.val.1⁻¹) = o.out := by rw [← hη']; group
  have hκ : c.out⁻¹ * carayolSimilRatPosToAdelic η.val.1 * c.out * k₀.1 ∈ K' :=
    K'.mul_mem hηK k₀.2
  have hgδ : g = carayolSimilRatPosToAdelic (γ₀ * η.val.1⁻¹) *
      (c.out * (c.out⁻¹ * carayolSimilRatPosToAdelic η.val.1 * c.out * k₀.1)) := by
    rw [← hg₀, map_mul, map_inv]; group
  generalize γ₀ * η.val.1⁻¹ = δ at hδ hgδ
  generalize c.out⁻¹ * carayolSimilRatPosToAdelic η.val.1 * c.out * k₀.1 = κ at hκ hgδ
  have hfix : carayolSimilActUHP τ₀ hsplit o.out (carayolSimilActUHP τ₀ hsplit δ⁻¹ z) =
      carayolSimilActUHP τ₀ hsplit δ⁻¹ z := by
    rw [← hδ, carayolSimilActUHP_mul, carayolSimilActUHP_mul,
      ← carayolSimilActUHP_mul τ₀ hsplit δ δ⁻¹, mul_inv_cancel, carayolSimilActUHP_one, hγz]
  have hsupp : c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * κ * h_pk q ∈ K' := by
    have h1 : carayolSimilRatPosToAdelic o.out * (c.out * κ * h_pk q) * k = c.out * κ := by
      rw [hgδ] at hg
      rw [← hδ, map_mul, map_mul, map_inv]
      exact conj_coincidence' hg
    rw [mem_of_coincidence' h1]; exact K'.mul_mem hκ (K'.inv_mem hkK)
  obtain ⟨q', hq', haq', hPq⟩ := hP κ hκ q hq haq
  obtain ⟨j, hj, hcj, hoj⟩ := hsurj c o ⟨_, hfix⟩ ⟨q', hq', haq', by
    have hrw : c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q' =
        (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * κ * h_pk q) *
          ((h_pk q')⁻¹ * κ * h_pk q)⁻¹ := by group
    rw [hrw]; exact K'.mul_mem hsupp (K'.inv_mem hPq)⟩
  obtain ⟨h1, h2⟩ := out_eq_of_heq comp orb j c o hcj hoj
  exact ⟨j, hj, δ, κ, hκ, by rw [h1]; exact hgδ, by rw [h2]; exact hδ⟩

/-- **Orbit dictionary, injectivity**: from the injectivity clause of the `G'` orbit contract,
two indices whose representatives lie in the same `K'`-component via `γ ∈ G'(ℚ)⁺` and are
`γ`-conjugate coincide. -/
theorem carayol_orbitDict_inj_of_contract {J : Type} (J₀ : Finset J)
    (comp : J → G'CurveComponents D d K') (orb : ∀ j : J, G'ConjOrbit D K' (comp j).out)
    (hinj : ∀ j₁ ∈ J₀, ∀ j₂ ∈ J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂)
    (j : J) (hj : j ∈ J₀) (j' : J) (hj' : j' ∈ J₀) (γ : carayolSimilRatPos D d)
    (hγ : ∃ κ ∈ K', ∃ κ' ∈ K',
      carayolSimilRatPosToAdelic γ * (comp j).out * κ = (comp j').out * κ')
    (hconj : γ * (orb j).out * γ⁻¹ = (orb j').out) : j = j' := by
  obtain ⟨κ, hκ, κ', hκ', hg⟩ := hγ
  have hcc : comp j = comp j' := by
    rw [← Quotient.out_eq (comp j), ← Quotient.out_eq (comp j')]
    refine Quotient.sound ⟨γ, ⟨κ * κ'⁻¹, K'.mul_mem hκ (K'.inv_mem hκ')⟩, ?_⟩
    change carayolSimilRatPosToAdelic γ * (comp j).out * (κ * κ'⁻¹) = (comp j').out
    rw [← mul_assoc, hg, mul_inv_cancel_right]
  have hγK : (comp j).out⁻¹ * carayolSimilRatPosToAdelic γ * (comp j).out ∈ K' := by
    have hrw : (comp j).out⁻¹ * carayolSimilRatPosToAdelic γ * (comp j).out = κ' * κ⁻¹ := by
      have hout : (comp j').out = (comp j).out := by rw [hcc]
      rw [hout] at hg
      have h2 : carayolSimilRatPosToAdelic γ * (comp j).out = (comp j).out * κ' * κ⁻¹ :=
        eq_mul_inv_of_mul_eq hg
      rw [mul_assoc, h2]; group
    rw [hrw]; exact K'.mul_mem hκ' (K'.inv_mem hκ)
  exact hinj j hj j' hj' hcc (heq_of_conj (comp j) (comp j') hcc (orb j) (orb j') γ hγK hconj)

end OrbitDict

end Lib.HilbertGalois.Carayol
