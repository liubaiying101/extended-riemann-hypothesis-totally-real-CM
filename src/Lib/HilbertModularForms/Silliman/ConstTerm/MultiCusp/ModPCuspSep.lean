module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CompletionCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext

/-!
# Mod-`p` Cusp Separation on `Y_base = Y / G`

1. `exists_gInvariant_crt_pair_abstract`: prime-avoidance + norm/orbit-product CRT separator for
   finite group actions over a local ring `RLoc`.
2. `exists_invariant_section_separating_cusps`: constructs an explicit `G`-invariant section
   `F ∈ Γ(Y, U.val)` separating two `G`-disjoint cusp closed points modulo `maximalIdeal O`.
3. `quotient_closedPoint_ne_of_sections_orbit_disjoint`: combines `CompletionCuspSep` with the
   quotient projection `TauCeti.InvariantQuotient.projection` to prove
   `M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O)` whenever the `G`-orbits of the `O`-sections
   are disjoint and `augIdeal ≤ Q` holds at `M.chart c₂`.
4. `cuspDiaSetoid` & `uniqueCuspOrbitFiberOfSep`: proves that every closed boundary point on
   `M.Y_base` has a unique (`Nat.card = 1`) `G_dia`-cusp-orbit fiber.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section AbstractCRT

/-- **Abstract `G`-Invariant CRT Pair (`ModPCuspSepGOne`):** given a finite group `G` acting by
`RLoc`-algebra automorphisms on `A_inf` (`act_mul : act (a * b) x = act b (act a x)`) and
`ev₁, ev₂ : A_inf →ₐ[RLoc] RLoc` such that `ev_g g = ev₁ ∘ act g` differs from `ev₂` mod `𝔪` for
every `g : G`, there exists a `G`-invariant element `F : A_inf` with `res(ev₁ F) = 1` and
`res(ev₂ F) = 0`. -/
theorem exists_gInvariant_crt_pair_abstract {RLoc A_inf G : Type} [CommRing RLoc]
    [IsLocalRing RLoc] [CommRing A_inf] [Algebra RLoc A_inf] [Group G] [Fintype G]
    (act : G → (A_inf ≃ₐ[RLoc] A_inf)) (act_one : ∀ x, act 1 x = x)
    (act_mul : ∀ a b x, act (a * b) x = act b (act a x)) (ev₁ ev₂ : A_inf →ₐ[RLoc] RLoc)
    (ev_g : G → A_inf →ₐ[RLoc] RLoc) (hev : ∀ g x, ev₁ (act g x) = ev_g g x)
    (hsep : ∀ g : G, ∃ f : A_inf,
      IsLocalRing.residue RLoc (ev_g g f) ≠ IsLocalRing.residue RLoc (ev₂ f)) :
    ∃ F : A_inf, (∀ g : G, act g F = F) ∧
      IsLocalRing.residue RLoc (ev₁ F) = 1 ∧ IsLocalRing.residue RLoc (ev₂ F) = 0 := by
  let k := IsLocalRing.ResidueField RLoc
  let res : RLoc →+* k := IsLocalRing.residue RLoc
  let I : Ideal A_inf := RingHom.ker (res.comp ev₂.toRingHom)
  let p : G → Ideal A_inf := fun g ↦ RingHom.ker (res.comp (ev_g g).toRingHom)
  have hp_prime : ∀ g : G, (p g).IsPrime := fun g ↦ RingHom.ker_isPrime _
  have hnot_sub : ∀ g : G, ¬ I ≤ p g := fun g hle ↦ by
    obtain ⟨f, hf⟩ := hsep g
    let y : A_inf := f - algebraMap RLoc A_inf (ev₂ f)
    have hyI : y ∈ I := by
      change res (ev₂ (f - algebraMap RLoc A_inf (ev₂ f))) = 0
      rw [map_sub, ev₂.commutes]
      change res (ev₂ f - ev₂ f) = 0
      rw [sub_self, map_zero]
    have hyp : y ∈ p g := hle hyI
    change res (ev_g g (f - algebraMap RLoc A_inf (ev₂ f))) = 0 at hyp
    rw [map_sub, (ev_g g).commutes] at hyp
    change res (ev_g g f - ev₂ f) = 0 at hyp
    rw [map_sub, sub_eq_zero] at hyp
    exact hf hyp
  have hex : ∃ x ∈ I, ∀ g : G, x ∉ p g := by
    by_contra hall
    push Not at hall
    have hsub : (I : Set A_inf) ⊆ ⋃ g ∈ (Finset.univ : Finset G), (p g : Set A_inf) :=
      fun x hx ↦ by
        obtain ⟨g, hg⟩ := hall x hx
        exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_univ g, hg⟩
    obtain ⟨g, -, hle⟩ := (Ideal.subset_union_prime (1 : G) (1 : G)
      fun g _ _ _ ↦ hp_prime g).mp hsub
    exact hnot_sub g hle
  obtain ⟨x, hxI, hxp⟩ := hex
  let P : A_inf := ∏ h : G, act h x
  have hP_inv : ∀ g : G, act g P = P := fun g ↦ by
    dsimp only [P]
    rw [map_prod]
    refine Finset.prod_bij (fun h _ ↦ h * g) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun h _ ↦ ⟨h * g⁻¹, Finset.mem_univ _, by simp⟩) (fun h _ ↦ ?_)
    exact (act_mul h g x).symm
  have hP_ev2 : res (ev₂ P) = 0 := by
    have hsplit : P = act 1 x * ∏ h ∈ Finset.univ.erase (1 : G), act h x :=
      (Finset.mul_prod_erase Finset.univ (fun h ↦ act h x) (Finset.mem_univ 1)).symm
    rw [hsplit, map_mul, map_mul, act_one]
    have hx0 : res (ev₂ x) = 0 := hxI
    rw [hx0, zero_mul]
  have hP_ev1_ne : res (ev₁ P) ≠ 0 := by
    have hev1 : res (ev₁ P) = ∏ h : G, res (ev_g h x) := by
      dsimp only [P]
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      rw [hev h x]
    rw [hev1, Finset.prod_ne_zero_iff]
    intro h _
    exact hxp h
  have hu : IsUnit (ev₁ P) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (ev₁ P)).mp hP_ev1_ne
  let u : RLocˣ := hu.unit
  refine ⟨algebraMap RLoc A_inf (u⁻¹ : RLocˣ) * P, fun g ↦ ?_, ?_, ?_⟩
  · rw [map_mul, (act g).commutes, hP_inv g]
  · rw [map_mul, ev₁.commutes]
    change res ((u⁻¹ : RLocˣ) * (u : RLocˣ)) = 1
    rw [Units.inv_mul, map_one]
  · rw [map_mul, ev₂.commutes, map_mul, hP_ev2, mul_zero]

end AbstractCRT

section InvariantOpenSep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

omit [IsAdicComplete (maximalIdeal O) O] in
/-- Open-section `O`-algebra evaluation `Γ(Y, U.val) →ₐ[O] O` from an `O`-section whose closed
point lies in `U.val`. -/
def openAlgebraEvalHom (sec : Spec (.of O) ⟶ Y) (hsec_over : sec ≫ toBase = 𝟙 (Spec (.of O)))
    {U : Y.Opens} (hU : IsAffineOpen U) (hc : sec (closedPoint O) ∈ U) :
    let _ := (openBaseRingHom toBase U).toAlgebra
    Γ(Y, U) →ₐ[O] O :=
  let _ := (openBaseRingHom toBase U).toAlgebra
  let secU : Spec (.of O) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι sec (by
      rw [Scheme.Opens.range_ι]
      exact range_section_subset_open_of_closedPoint_mem U sec hc)
  let ev0 : Γ(Y, U) →+* O := (Spec.preimage (secU ≫ hU.isoSpec.hom)).hom
  { toRingHom := ev0
    commutes' := fun o ↦ by
      have hspec : Spec.map (CommRingCat.ofHom ev0) ≫ hU.fromSpec = sec := by
        have hs := Spec.map_preimage (secU ≫ hU.isoSpec.hom)
        change Spec.map (Spec.preimage (secU ≫ hU.isoSpec.hom)) ≫ hU.fromSpec = sec
        rw [hs, Category.assoc, hU.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
      have hmap : Spec.map (CommRingCat.ofHom (ev0.comp (openBaseRingHom toBase U))) =
          Spec.map (CommRingCat.ofHom (RingHom.id O)) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp,
          show CommRingCat.ofHom (RingHom.id O) = 𝟙 (CommRingCat.of O) from rfl, Spec.map_id,
          specMap_openBaseRingHom toBase hU, ← Category.assoc, hspec, hsec_over]
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp (Spec.map_injective hmap)) o }

omit [IsAdicComplete (maximalIdeal O) O] in
theorem specMap_openAlgebraEvalHom (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ toBase = 𝟙 (Spec (.of O))) {U : Y.Opens} (hU : IsAffineOpen U)
    (hc : sec (closedPoint O) ∈ U) :
    let _ := (openBaseRingHom toBase U).toAlgebra
    Spec.map (CommRingCat.ofHom (openAlgebraEvalHom sec hsec_over hU hc).toRingHom) ≫
        hU.fromSpec = sec := by
  dsimp only [openAlgebraEvalHom]
  have hs := Spec.map_preimage (IsOpenImmersion.lift U.ι sec (by
    rw [Scheme.Opens.range_ι]
    exact range_section_subset_open_of_closedPoint_mem U sec hc) ≫ hU.isoSpec.hom)
  change Spec.map (Spec.preimage _) ≫ hU.fromSpec = sec
  rw [hs, Category.assoc, hU.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]

omit [IsAdicComplete (maximalIdeal O) O] in
/-- **Invariant Affine Separator:** on any `G`-invariant affine open `U` containing the closed points
of two `O`-sections `sec₁, sec₂` with disjoint `G`-orbits (`∀ g, (σ g).asIso.hom (sec₁ (closedPoint O)) ≠ sec₂ (closedPoint O)`),
constructs a `G`-invariant regular function `F ∈ Γ(Y, U.val)` separating them mod `maximalIdeal O`. -/
theorem exists_invariant_section_separating_cusps {G : Type} [Group G] [Fintype G]
    (σ : G →* Aut Y) (hσ_over : ∀ g : G, (σ g).asIso.hom ≫ toBase = toBase)
    (U : InvariantAffineOpens σ)
    (sec₁ sec₂ : Spec (.of O) ⟶ Y)
    (hsec₁_over : sec₁ ≫ toBase = 𝟙 (Spec (.of O)))
    (hsec₂_over : sec₂ ≫ toBase = 𝟙 (Spec (.of O)))
    (hc₁ : sec₁ (closedPoint O) ∈ U.val) (hc₂ : sec₂ (closedPoint O) ∈ U.val)
    (hsep_pt : ∀ g : G, (σ g).asIso.hom (sec₁ (closedPoint O)) ≠ sec₂ (closedPoint O)) :
    let _ := (openBaseRingHom toBase U.val).toAlgebra
    let _ := Scheme.sectionsMulSemiringAction σ U.property.2
    let ev₁ := openAlgebraEvalHom sec₁ hsec₁_over U.property.1 hc₁
    let ev₂ := openAlgebraEvalHom sec₂ hsec₂_over U.property.1 hc₂
    ∃ F : Γ(Y, U.val), (∀ g : G, g • F = F) ∧
      IsLocalRing.residue O (ev₁ F) = 1 ∧ IsLocalRing.residue O (ev₂ F) = 0 := by
  let _ := (openBaseRingHom toBase U.val).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction σ U.property.2
  let actHom : G → Γ(Y, U.val) →+* Γ(Y, U.val) := fun g ↦
    ((σ g).asIso.hom.appLE U.val U.val (U.property.2.preimage_eq g).ge).hom
  have hact_base : ∀ (g : G) (o : O),
      actHom g (openBaseRingHom toBase U.val o) = openBaseRingHom toBase U.val o := fun g o ↦ by
    have hmap : Spec.map (CommRingCat.ofHom ((actHom g).comp (openBaseRingHom toBase U.val))) =
        Spec.map (CommRingCat.ofHom (openBaseRingHom toBase U.val)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_openBaseRingHom toBase U.property.1]
      have hspec : Spec.map (CommRingCat.ofHom (actHom g)) ≫ U.property.1.fromSpec =
          U.property.1.fromSpec ≫ (σ g).asIso.hom :=
        U.property.1.SpecMap_appLE_fromSpec (σ g).asIso.hom U.property.1 _
      rw [← Category.assoc, hspec, Category.assoc, hσ_over g]
    exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp (Spec.map_injective hmap)) o
  have hact_eq : ∀ (g : G) (x : Γ(Y, U.val)), g⁻¹ • x = actHom g x := fun g x ↦
    (Scheme.appLE_apply_eq_inv_smul U.property.2 g x).symm
  let act : G → (Γ(Y, U.val) ≃ₐ[O] Γ(Y, U.val)) := fun g ↦
    { (MulSemiringAction.toRingEquiv G Γ(Y, U.val) g⁻¹) with
      commutes' := fun o ↦ by
        change g⁻¹ • openBaseRingHom toBase U.val o = openBaseRingHom toBase U.val o
        rw [hact_eq g, hact_base g o] }
  have hact_one : ∀ x, act 1 x = x := fun x ↦ by
    change (1 : G)⁻¹ • x = x; rw [inv_one, one_smul]
  have hact_mul : ∀ a b x, act (a * b) x = act b (act a x) := fun a b x ↦ by
    change (a * b)⁻¹ • x = b⁻¹ • (a⁻¹ • x)
    rw [mul_inv_rev, mul_smul]
  let ev₁ := openAlgebraEvalHom sec₁ hsec₁_over U.property.1 hc₁
  let ev₂ := openAlgebraEvalHom sec₂ hsec₂_over U.property.1 hc₂
  let ev_g : G → Γ(Y, U.val) →ₐ[O] O := fun g ↦ ev₁.comp (act g).toAlgHom
  have hsep : ∀ g : G, ∃ f : Γ(Y, U.val),
      IsLocalRing.residue O (ev_g g f) ≠ IsLocalRing.residue O (ev₂ f) := fun g ↦ by
    let p₁ : Ideal Γ(Y, U.val) := RingHom.ker ((IsLocalRing.residue O).comp (ev_g g).toRingHom)
    let p₂ : Ideal Γ(Y, U.val) := RingHom.ker ((IsLocalRing.residue O).comp ev₂.toRingHom)
    have hp₁ : p₁.IsMaximal := by
      refine Ideal.Quotient.maximal_of_isField _ ?_
      let e := RingHom.quotientKerEquivOfSurjective (f := (IsLocalRing.residue O).comp (ev_g g).toRingHom)
        fun r ↦ by
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
          exact ⟨algebraMap O Γ(Y, U.val) o, by simp [(ev_g g).commutes]⟩
      exact e.toMulEquiv.isField (Field.toIsField _)
    have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
      have hspec : Spec.map (CommRingCat.ofHom (ev_g g).toRingHom) ≫ U.property.1.fromSpec =
          sec₁ ≫ (σ g).asIso.hom := by
        change Spec.map (CommRingCat.ofHom (ev₁.toRingHom.comp (act g).toRingHom)) ≫
            U.property.1.fromSpec = _
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        have hact_spec : Spec.map (CommRingCat.ofHom (act g).toRingHom) ≫ U.property.1.fromSpec =
            U.property.1.fromSpec ≫ (σ g).asIso.hom := by
          have hs : (act g).toRingHom = actHom g := RingHom.ext fun x ↦ hact_eq g x
          rw [hs]
          exact U.property.1.SpecMap_appLE_fromSpec (σ g).asIso.hom U.property.1 _
        rw [hact_spec, ← Category.assoc, specMap_openAlgebraEvalHom]
      have hker : ∀ (ev : Γ(Y, U.val) →+* O) (f : Γ(Y, U.val)),
          f ∈ RingHom.ker ((IsLocalRing.residue O).comp ev) ↔
            f ∈ (Spec.map (CommRingCat.ofHom ev) (closedPoint O)).asIdeal := fun ev f ↦ by
        change IsLocalRing.residue O (ev f) = 0 ↔ ev f ∈ maximalIdeal O
        exact IsLocalRing.residue_eq_zero_iff _
      have hpt_eq : Spec.map (CommRingCat.ofHom (ev_g g).toRingHom) (closedPoint O) =
          Spec.map (CommRingCat.ofHom ev₂.toRingHom) (closedPoint O) := by
        apply PrimeSpectrum.ext; ext f
        rw [← hker, ← hker]
        exact (congrArg (f ∈ ·) heq).to_iff
      let cp : Spec (.of O) := closedPoint O
      have hfin := congrArg U.property.1.fromSpec hpt_eq
      change (Spec.map (CommRingCat.ofHom (ev_g g).toRingHom) ≫ U.property.1.fromSpec) cp =
          (Spec.map (CommRingCat.ofHom ev₂.toRingHom) ≫ U.property.1.fromSpec) cp at hfin
      rw [hspec, specMap_openAlgebraEvalHom] at hfin
      exact hsep_pt g hfin
    have hnot_le : ¬ p₁ ≤ p₂ := fun hle ↦ hp_ne (hp₁.eq_of_le (RingHom.ker_isPrime _).ne_top hle)
    obtain ⟨f, hf₁, hf₂⟩ := Set.not_subset.mp hnot_le
    refine ⟨f, fun heq ↦ hf₂ ?_⟩
    change IsLocalRing.residue O (ev₂ f) = 0
    rw [← heq]
    exact hf₁
  obtain ⟨F, hF_inv, h1, h0⟩ := exists_gInvariant_crt_pair_abstract act hact_one hact_mul
    ev₁ ev₂ ev_g (fun _ _ ↦ rfl) hsep
  refine ⟨F, fun g ↦ ?_, h1, h0⟩
  have hg := hF_inv g⁻¹
  change (g⁻¹)⁻¹ • F = F at hg
  rwa [inv_inv] at hg

end InvariantOpenSep

section QuotientCuspSep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- **Quotient Mod-`p` Cusp Separation:** for `M : MultiCuspTateModel P p 𝔫 O` with
`M.π_quot = TauCeti.InvariantQuotient.projection σ hσ`, if `M.Y` has normal local G-ring stalk at
`(M.chart c₂).c` satisfying the `augIdeal ≤ Q` condition, and the `G`-orbit of `(M.chart c₁).section_`
does not meet `(M.chart c₂).section_`, then `M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O)`
on `M.Y_base`. -/
theorem quotient_closedPoint_ne_of_sections_orbit_disjoint
    (M : MultiCuspTateModel P p 𝔫 O) {G : Type} [Group G] [Fintype G]
    (σ : G →* Aut M.Y) (hσ_over : ∀ g : G, (σ g).asIso.hom ≫ M.toBase = M.toBase)
    (hσ : HasInvariantAffineCover σ) (e_base : M.Y_base ≅ quotient σ)
    (hπ : M.π_quot ≫ e_base.hom = projection σ hσ)
    (c₁ c₂ : CuspPUnramFin p 𝔫)
    [IsDomain (M.Y.presheaf.stalk (M.chart c₂).c)]
    [IsIntegrallyClosed (M.Y.presheaf.stalk (M.chart c₂).c)]
    [IsGRing (M.Y.presheaf.stalk (M.chart c₂).c)]
    (haug : ∀ (g : G) (hpt : ((M.chart c₁).section_ ≫ (σ g).asIso.hom) (closedPoint O) =
        (M.chart c₂).c) (Q : Ideal (M.chart c₂).T), Q.IsPrime →
      Q.comap (formalRingQ0LatAdicLiftHom (M.chart c₂).ψ) =
        RingHom.ker (sectionCompletedEvalHom (M.chart c₂)
          ((M.chart c₁).section_ ≫ (σ g).asIso.hom) hpt) →
      FormalRingQ0Lat.augIdeal O ≤ Q)
    (hdisj : ∀ g : G, (M.chart c₁).section_ ≫ (σ g).asIso.hom ≠ (M.chart c₂).section_) :
    M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O) := by
  have hsep_pt : ∀ g : G, (σ g).asIso.hom ((M.chart c₁).c) ≠ (M.chart c₂).c := fun g ↦ by
    have hsec_over : ((M.chart c₁).section_ ≫ (σ g).asIso.hom) ≫ M.toBase = 𝟙 (Spec (.of O)) := by
      rw [Category.assoc, hσ_over g, (M.chart c₁).section_over]
    have hne := closedPoint_ne_of_section_ne (M.chart c₂)
      ((M.chart c₁).section_ ≫ (σ g).asIso.hom) hsec_over (hdisj g) (haug g)
    let cp : Spec (.of O) := closedPoint O
    change ((M.chart c₁).section_ ≫ (σ g).asIso.hom) cp ≠ (M.chart c₂).c at hne
    rwa [Scheme.Hom.comp_apply, (M.chart c₁).section_closedPoint] at hne
  intro hquot
  let cov := invariantAffineCover σ hσ
  let U : InvariantAffineOpens σ := Scheme.Cover.idx cov (M.chart c₂).c
  have hc₂U : (M.chart c₂).c ∈ U.val :=
    U.property.1.range_fromSpec.le (Scheme.Cover.covers cov (M.chart c₂).c)
  have hq_proj : projection σ hσ (M.chart c₁).c = projection σ hσ (M.chart c₂).c := by
    have he := congrArg e_base.hom hquot
    rw [MultiCuspTateModel.sec_closedPoint, MultiCuspTateModel.sec_closedPoint,
      ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hπ] at he
    exact he
  have hc₁U : (M.chart c₁).c ∈ U.val := by
    let _ := Scheme.sectionsMulSemiringAction σ U.property.2
    have hpb := isPullback_projection_fromSpec hσ U
    obtain ⟨p₂, hp₂⟩ : (M.chart c₂).c ∈ Set.range U.property.1.fromSpec :=
      U.property.1.range_fromSpec.ge hc₂U
    have himg : projection σ hσ (M.chart c₁).c ∈ Set.range (chartι σ U) := by
      rw [hq_proj, ← hp₂, ← Scheme.Hom.comp_apply, fromSpec_projection hσ U, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := himg
    have heq_img := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hpb ⊤
    have hmem_pre : (M.chart c₁).c ∈ (projection σ hσ) ⁻¹ᵁ ((chartι σ U) ''ᵁ ⊤) := by
      change projection σ hσ (M.chart c₁).c ∈ (chartι σ U).base '' Set.univ
      rw [Set.image_univ, ← hy]; exact ⟨y, rfl⟩
    rw [← heq_img] at hmem_pre
    rcases hmem_pre with ⟨w, _, hw⟩
    exact U.property.1.range_fromSpec.le ⟨w, hw⟩
  let _ := Scheme.sectionsMulSemiringAction σ U.property.2
  obtain ⟨p₁, hp₁⟩ : (M.chart c₁).c ∈ Set.range U.property.1.fromSpec :=
    U.property.1.range_fromSpec.ge hc₁U
  obtain ⟨p₂, hp₂⟩ : (M.chart c₂).c ∈ Set.range U.property.1.fromSpec :=
    U.property.1.range_fromSpec.ge hc₂U
  have hproj_eq :
      AffineInvariantQuotient.projection Γ(M.Y, U.val) G p₁ =
        AffineInvariantQuotient.projection Γ(M.Y, U.val) G p₂ := by
    apply (chartι σ U).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← fromSpec_projection hσ U,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp₁, hp₂, hq_proj]
  obtain ⟨g, hg⟩ := (affineProjection_eq_iff_exists_fromSpec_eq U p₁ p₂).mp hproj_eq
  rw [hp₁, hp₂] at hg
  exact hsep_pt g hg.symm

/-- Elementary prime-to-`𝔫` diamond-step relation on `CuspPUnramFin p 𝔫`. -/
def cuspDiaStep (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (c₁ c₂ : CuspPUnramFin p 𝔫) : Prop :=
  ∃ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    c₁.1 = mkAdelicCusp 𝔫 g ∧ c₂.1 = mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞))

/-- Equivalence relation (`G_dia`-orbit) on `CuspPUnramFin p 𝔫` generated by `cuspDiaStep`. -/
def cuspDiaSetoid (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Setoid (CuspPUnramFin p 𝔫) :=
  Relation.EqvGen.setoid (cuspDiaStep p 𝔫)

theorem cuspDiaSetoid_sec_eq (M : MultiCuspTateModel P p 𝔫 O)
    {c₁ c₂ : CuspPUnramFin p 𝔫} (hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    M.sec c₁ = M.sec c₂ := by
  change Relation.EqvGen (cuspDiaStep p 𝔫) c₁ c₂ at hrel
  induction hrel with
  | rel x y hxy =>
    rcases hxy with ⟨𝔞, g, hx, hy⟩
    have hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 := hx ▸ x.2
    have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 := hy ▸ y.2
    have hx' : x = ⟨mkAdelicCusp 𝔫 g, hg⟩ := Subtype.ext hx
    have hy' : y = ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ := Subtype.ext hy
    rw [hx', hy']
    exact (M.hsec_dia 𝔞 g hg hg').symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Unique (`Nat.card = 1`) Cusp-Orbit Fiber:** if `G_dia`-inequivalent cusps map `closedPoint O`
to distinct closed points of `M.Y_base`, then the fiber of `Quotient (cuspDiaSetoid p 𝔫)` over any
closed boundary point `M.sec c₀ (closedPoint O)` is a `Unique` singleton. -/
@[instance_reducible]
noncomputable def uniqueCuspOrbitFiberOfSep (M : MultiCuspTateModel P p 𝔫 O)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O))
    (c₀ : CuspPUnramFin p 𝔫) :
    Unique { q : Quotient (cuspDiaSetoid p 𝔫) //
      Quotient.lift (fun c ↦ M.sec c (closedPoint O))
        (fun _ _ h ↦ congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦ f (closedPoint O))
          (cuspDiaSetoid_sec_eq M h)) q = M.sec c₀ (closedPoint O) } where
  default := ⟨⟦c₀⟧, rfl⟩
  uniq q := by
    rcases q with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ c =>
      apply Subtype.ext
      apply Quotient.sound
      by_contra hnot
      exact hsep c c₀ hnot hq

end QuotientCuspSep

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
