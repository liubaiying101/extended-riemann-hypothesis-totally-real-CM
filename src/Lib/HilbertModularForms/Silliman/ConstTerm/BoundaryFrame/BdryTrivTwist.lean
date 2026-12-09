module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.ModPCuspSep
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Boundary Ring Surjectivity and Trivialization Twisting for `bdryEvalO`

1. `exists_bdryRing_lift_of_diaInvariant` & `exists_bdryRing_unit_lift_of_diaInvariant`:
   under mod-`p` cusp separation (`sec c₁ (closedPoint O) ≠ sec c₂ (closedPoint O)` for
   `G_dia`-inequivalent cusps), CRT + Nakayama over the DVR `O` shows `CB.σ_O` maps `CB.A_O`
   surjectively onto all `G_dia`-invariant cusp functions `CuspPUnramFin p 𝔫 → O`, so every
   `G_dia`-invariant cusp unit family `u : CuspPUnramFin p 𝔫 → Oˣ` (in particular `tateU₀`)
   lifts uniquely to a unit `u_A : CB.A_Oˣ`.
2. `trivialAutOfUnit` & `trivAutUnit_trivialAutOfUnit`: explicit automorphism of
   `InvertibleSheaf.trivial (Spec (.of A))` scaling by `u : Aˣ`.
3. `bdryEvalO_comp_trivialAutOfUnit` & `exists_htrivO_absorbing_cuspUnit`: twisting `htrivO`
   by `trivialAutOfUnit u` multiplies `bdryEvalO D hpos htrivO q r s₀` pointwise at every cusp
   `c` by `(D.closedBoundary.σ_O u.1 c)^q`, absorbing any `G_dia`-invariant cusp unit directly
   into the `O_unr`-level trivialization `htrivO` of `S7OLevelAnalyticFrameInput D`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section BoundaryRingSurjectivity

variable {F : Type} [Field F] [NumberField F]

/-- `CB.σ_O a` is constant on `cuspDiaSetoid p 𝔫`-equivalence classes. -/
theorem S7ClosedBoundaryO.σ_O_eq_of_cuspDiaSetoid {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (a : CB.A_O)
    {c₁ c₂ : CuspPUnramFin p 𝔫} (hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    CB.σ_O a c₁ = CB.σ_O a c₂ := by
  change Relation.EqvGen (cuspDiaStep p 𝔫) c₁ c₂ at hrel
  induction hrel with
  | rel x y hxy =>
    rcases hxy with ⟨𝔞, g, hx, hy⟩
    have hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 := hx ▸ x.2
    have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 := hy ▸ y.2
    have hx' : x = ⟨mkAdelicCusp 𝔫 g, hg⟩ := Subtype.ext hx
    have hy' : y = ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ := Subtype.ext hy
    rw [hx', hy']
    exact (CB.hσ_O_dia a 𝔞 g hg hg').symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **CRT + Nakayama Surjectivity of `CB.σ_O` onto `G_dia`-Invariant Cusp Functions:**
if `G_dia`-inequivalent cusps map `closedPoint O` to distinct closed points of `Y_O`, then every
`cuspDiaSetoid`-invariant function `f : CuspPUnramFin p 𝔫 → O` lies in the image of `CB.σ_O`. -/
theorem exists_bdryRing_lift_of_diaInvariant {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} [Finite (CuspPUnramFin p 𝔫)]
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      sec c₁ (closedPoint O) ≠ sec c₂ (closedPoint O))
    (f : CuspPUnramFin p 𝔫 → O)
    (hf : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → f c₁ = f c₂) :
    ∃ a : CB.A_O, CB.σ_O a = f := by
  let Q := Quotient (cuspDiaSetoid p 𝔫)
  let _ : Fintype (CuspPUnramFin p 𝔫) := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite _
  let σQ : CB.A_O →ₐ[O] (Q → O) :=
    { toFun := fun a q ↦ Quotient.lift (fun c ↦ CB.σ_O a c)
        (fun _ _ h ↦ S7ClosedBoundaryO.σ_O_eq_of_cuspDiaSetoid CB a h) q
      map_one' := funext fun q ↦ Quotient.inductionOn q fun c ↦ by
        change CB.σ_O 1 c = 1; rw [map_one]; rfl
      map_mul' := fun a b ↦ funext fun q ↦ Quotient.inductionOn q fun c ↦ by
        change CB.σ_O (a * b) c = CB.σ_O a c * CB.σ_O b c; rw [map_mul]; rfl
      map_zero' := funext fun q ↦ Quotient.inductionOn q fun c ↦ by
        change CB.σ_O 0 c = 0; rw [map_zero]; rfl
      map_add' := fun a b ↦ funext fun q ↦ Quotient.inductionOn q fun c ↦ by
        change CB.σ_O (a + b) c = CB.σ_O a c + CB.σ_O b c; rw [map_add]; rfl
      commutes' := fun o ↦ funext fun q ↦ Quotient.inductionOn q fun c ↦ by
        change CB.σ_O (algebraMap O CB.A_O o) c = o; rw [CB.σ_O.commutes]; rfl }
  let ev (q : Q) : CB.A_O →+* O := (Pi.evalRingHom (fun _ : Q ↦ O) q).comp σQ.toRingHom
  let m (q : Q) : Ideal CB.A_O := RingHom.ker ((IsLocalRing.residue O).comp (ev q))
  have hm_max (q : Q) : (m q).IsMaximal := by
    refine Ideal.Quotient.maximal_of_isField _ ?_
    have hsurj : Function.Surjective ((IsLocalRing.residue O).comp (ev q)) := fun r ↦ by
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨algebraMap O CB.A_O o, by
        change IsLocalRing.residue O (σQ (algebraMap O CB.A_O o) q) = IsLocalRing.residue O o
        rw [σQ.commutes]; rfl⟩
    exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField _)
  have hm_ne : Pairwise fun q₁ q₂ : Q ↦ m q₁ ≠ m q₂ := by
    intro q₁ q₂ hne heq
    let c₁ : CuspPUnramFin p 𝔫 := Quotient.out q₁
    let c₂ : CuspPUnramFin p 𝔫 := Quotient.out q₂
    have hrel : ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ := fun hr ↦ hne <| by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound hr
    have hev_out : ∀ q : Q, ev q =
        (Pi.evalRingHom (fun _ : CuspPUnramFin p 𝔫 ↦ O) (Quotient.out q)).comp CB.σ_O.toRingHom := by
      intro q; ext a
      change Quotient.lift _ _ q = CB.σ_O a (Quotient.out q)
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    have hpt : PrimeSpectrum.comap ((Pi.evalRingHom _ c₁).comp CB.σ_O.toRingHom) (closedPoint O) =
        PrimeSpectrum.comap ((Pi.evalRingHom _ c₂).comp CB.σ_O.toRingHom) (closedPoint O) := by
      apply PrimeSpectrum.ext; ext a
      have hiff : ∀ q : Q,
          a ∈ (PrimeSpectrum.comap ((Pi.evalRingHom _ (Quotient.out q)).comp CB.σ_O.toRingHom)
            (closedPoint O)).asIdeal ↔ a ∈ m q := fun q ↦ by
        change ((Pi.evalRingHom _ (Quotient.out q)).comp CB.σ_O.toRingHom) a ∈ maximalIdeal O ↔
          IsLocalRing.residue O (ev q a) = 0
        rw [← hev_out q, IsLocalRing.residue_eq_zero_iff]
      rw [hiff q₁, hiff q₂, heq]
    have hsec_eq := congrArg CB.iBdry_O.base hpt
    have hfac : ∀ c : CuspPUnramFin p 𝔫,
        CB.iBdry_O.base (PrimeSpectrum.comap ((Pi.evalRingHom _ c).comp CB.σ_O.toRingHom)
          (closedPoint O)) = sec c (closedPoint O) := fun c ↦ by
      have h := congrArg (fun φ : Spec (.of O) ⟶ Y_O ↦ φ (closedPoint O)) (CB.hsec_factor c)
      exact h
    rw [hfac c₁, hfac c₂] at hsec_eq
    exact hsep c₁ c₂ hrel hsec_eq
  have hm_coprime : Pairwise fun q₁ q₂ : Q ↦ IsCoprime (m q₁) (m q₂) := fun q₁ q₂ hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr ((hm_max q₁).coprime_of_ne (hm_max q₂) (hm_ne hne))
  have hmod_surj : ∀ g : Q → O, ∃ a : CB.A_O, ∀ q : Q, g q - σQ a q ∈ maximalIdeal O := by
    intro g
    let eCRT := Ideal.quotientInfRingEquivPiQuotient m hm_coprime
    obtain ⟨x, hx⟩ := eCRT.surjective (fun q ↦ Ideal.Quotient.mk (m q) (algebraMap O CB.A_O (g q)))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨a, fun q ↦ ?_⟩
    have hq := congrFun hx q
    change Ideal.Quotient.mk (m q) a = Ideal.Quotient.mk (m q) (algebraMap O CB.A_O (g q)) at hq
    have hmem : algebraMap O CB.A_O (g q) - a ∈ m q := Ideal.Quotient.eq.mp hq.symm
    change IsLocalRing.residue O (ev q (algebraMap O CB.A_O (g q) - a)) = 0 at hmem
    rw [map_sub, IsLocalRing.residue_eq_zero_iff] at hmem
    have hcom : ev q (algebraMap O CB.A_O (g q)) = g q := by
      change σQ (algebraMap O CB.A_O (g q)) q = g q; rw [σQ.commutes]; rfl
    rwa [hcom] at hmem
  let N : Submodule O (Q → O) := LinearMap.range σQ.toLinearMap
  have htop_le : (⊤ : Submodule O (Q → O)) ≤ N ⊔ (maximalIdeal O • (⊤ : Submodule O (Q → O))) := by
    intro g _
    obtain ⟨a, ha⟩ := hmod_surj g
    have hdiff : g - σQ a ∈ maximalIdeal O • (⊤ : Submodule O (Q → O)) := by
      have hsum : g - σQ a = ∑ q : Q, (g q - σQ a q) • Pi.single q (1 : O) := by
        ext q'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem_smul (ha q) Submodule.mem_top
    have hdecomp : g = σQ a + (g - σQ a) := (add_sub_cancel (σQ a) g).symm
    rw [hdecomp]
    exact Submodule.add_mem_sup ⟨a, rfl⟩ hdiff
  have hN_top : N = ⊤ := by
    have hfg : (⊤ : Submodule O (Q → O)).FG := Module.Finite.fg_top
    have hle : maximalIdeal O ≤ Ring.jacobson O := by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal O) bot_ne_top]
    exact eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson hfg hle htop_le)
  let fQ : Q → O := Quotient.lift f hf
  have hfQ_mem : fQ ∈ N := by rw [hN_top]; trivial
  obtain ⟨a, ha⟩ := hfQ_mem
  refine ⟨a, funext fun c ↦ ?_⟩
  exact congrFun ha ⟦c⟧

/-- Every `cuspDiaSetoid`-invariant cusp unit family `u : CuspPUnramFin p 𝔫 → Oˣ` lifts uniquely
to a unit `u_A : CB.A_Oˣ` with `CB.σ_O u_A.1 c = (u c : O)` under mod-`p` cusp separation. -/
theorem exists_bdryRing_unit_lift_of_diaInvariant {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} [Finite (CuspPUnramFin p 𝔫)]
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      sec c₁ (closedPoint O) ≠ sec c₂ (closedPoint O))
    (u : CuspPUnramFin p 𝔫 → Oˣ)
    (hu : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → u c₁ = u c₂) :
    ∃ u_A : CB.A_Oˣ, ∀ c : CuspPUnramFin p 𝔫, CB.σ_O u_A.1 c = (u c : O) := by
  obtain ⟨a, ha⟩ := exists_bdryRing_lift_of_diaInvariant CB hsep (fun c ↦ (u c : O))
    (fun c₁ c₂ h ↦ congrArg Units.val (hu c₁ c₂ h))
  obtain ⟨b, hb⟩ := exists_bdryRing_lift_of_diaInvariant CB hsep (fun c ↦ ((u c)⁻¹ : Oˣ).1)
    (fun c₁ c₂ h ↦ congrArg (fun x : Oˣ ↦ (x⁻¹).1) (hu c₁ c₂ h))
  have hab : a * b = 1 := CB.hσ_O_inj <| by
    rw [map_mul, map_one, ha, hb]; ext c; exact Units.mul_inv (u c)
  have hba : b * a = 1 := mul_comm a b ▸ hab
  exact ⟨⟨a, b, hab, hba⟩, fun c ↦ congrFun ha c⟩

end BoundaryRingSurjectivity

section TrivializationTwist

variable {F : Type} [Field F] [NumberField F]

/-- Automorphism of `InvertibleSheaf.trivial (Spec (.of A))` scaling by a unit `u : Aˣ`. -/
def trivialAutOfUnit {A : Type} [CommRing A] (u : Aˣ) :
    InvertibleSheaf.trivial (Spec (.of A)) ≅ InvertibleSheaf.trivial (Spec (.of A)) :=
  let Z := Spec (.of A)
  let r : Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of A)).inv u.1
  let rInv : Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of A)).inv (u⁻¹).1
  let uIso : 𝟙_ Z.Modules ≅ 𝟙_ Z.Modules :=
    { hom := (𝟙_ Z.Modules).globalSectionsSmul r
      inv := (𝟙_ Z.Modules).globalSectionsSmul rInv
      hom_inv_id := by
        rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm, u.mul_inv, map_one,
          Scheme.Modules.globalSectionsSmul_one]
      inv_hom_id := by
        rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm, u.inv_mul, map_one,
          Scheme.Modules.globalSectionsSmul_one] }
  InvertibleSheaf.trivialIsoTensorUnit Z ≪≫ ObjectProperty.isoMk _ uIso ≪≫
    (InvertibleSheaf.trivialIsoTensorUnit Z).symm

private lemma unitEndScalar_globalSectionsSmul {Z : Scheme.{0}} (r : Γ(Z, ⊤)) :
    unitEndScalar ((𝟙_ Z.Modules).globalSectionsSmul r) = r := by
  change ((𝟙_ Z.Modules).globalSectionsSmul r).app ⊤ (1 : Γ(Z, ⊤)) = r
  rw [Scheme.Modules.globalSectionsSmul_app]
  have hid : Z.presheaf.map (⊤ : Z.Opens).leTop.op = 𝟙 _ := by
    rw [show (⊤ : Z.Opens).leTop.op = 𝟙 _ from rfl]
    exact Z.presheaf.map_id _
  rw [hid, CommRingCat.id_apply]
  exact mul_one r

theorem trivAutUnit_trivialAutOfUnit {A : Type} [CommRing A] (u : Aˣ) :
    trivAutUnit (trivialAutOfUnit u) =
      Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom u := by
  apply Units.ext
  change unitEndScalar (trivIsoToUnitIso (trivialAutOfUnit u)).hom =
    (Scheme.ΓSpecIso (.of A)).inv u.1
  have hhom : (trivIsoToUnitIso (trivialAutOfUnit u)).hom =
      (𝟙_ (Spec (.of A)).Modules).globalSectionsSmul ((Scheme.ΓSpecIso (.of A)).inv u.1) := by
    dsimp only [trivIsoToUnitIso, trivialAutOfUnit, Functor.mapIso_hom, Iso.trans_hom,
      Iso.symm_hom, ObjectProperty.isoMk_hom, ObjectProperty.ι_map]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have h1 : (InvertibleSheaf.trivialIsoTensorUnit (Spec (.of A))).inv.hom ≫
        (InvertibleSheaf.trivialIsoTensorUnit (Spec (.of A))).hom.hom = 𝟙 _ :=
      congrArg (·.hom) (InvertibleSheaf.trivialIsoTensorUnit (Spec (.of A))).inv_hom_id
    rw [reassoc_of% h1, ← Category.assoc _ ((InvertibleSheaf.trivialIsoTensorUnit (Spec (.of A))).inv.hom),
      Category.assoc _ _ ((InvertibleSheaf.trivialIsoTensorUnit (Spec (.of A))).hom.hom),
      h1, Category.comp_id]; rfl
  rw [hhom]
  exact unitEndScalar_globalSectionsSmul _

private lemma pushforward_map_app_top {Z Y : Scheme.{0}} (i : Z ⟶ Y) {M N : Z.Modules}
    (f : M ⟶ N) (x : Γ((Scheme.Modules.pushforward i).obj M, ⊤)) :
    (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i).map f)).hom) x =
      f.app ⊤ (x : Γ(M, ⊤)) := rfl

private lemma tilde_isoTop_inv_smul_inv {A : Type} [CommRing A] (M : ModuleCat A) (a : A)
    (y : Γ(tilde (R := .of A) M, ⊤)) :
    (tilde.isoTop (R := CommRingCat.of A) M).inv.hom ((Scheme.ΓSpecIso (.of A)).inv a • y) =
      a • (tilde.isoTop (R := CommRingCat.of A) M).inv.hom y := by
  have hsm := Scheme.Modules.smul_Spec_def (M := tilde (R := .of A) M) (U := ⊤) a y
  have hid : (Spec (.of A)).presheaf.map (⊤ : (Spec (.of A)).Opens).leTop.op = 𝟙 _ := by
    rw [show (⊤ : (Spec (.of A)).Opens).leTop.op = 𝟙 _ from rfl]
    exact (Spec (.of A)).presheaf.map_id _
  rw [hid, ConcreteCategory.id_apply] at hsm
  exact (congrArg (tilde.isoTop (R := CommRingCat.of A) M).inv.hom hsm.symm).trans
    (((tilde.isoTop (R := CommRingCat.of A) M).inv.hom).map_smul a y)

/-- Generic trivialization-twist formula for `bdryEvalO_gen`: twisting `htrivO` by
`trivialAutOfUnit u` multiplies `bdryEvalO_gen` pointwise by `(σ_O u.1 ·) ^ q`. -/
theorem bdryEvalO_gen_comp_trivialAutOfUnit {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O A_O : Type}
    [CommRing O] [CommRing A_O] [Algebra O A_O] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O))
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules) (i_O : Spec (.of A_O) ⟶ Y_O)
    (hi_O : i_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O)))
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)) (k : ℤ)
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule k σ_O; cuspSkyscraperSheaf i_O (C_pkSpace p k 𝔫 O)))
    (htrivO : (InvertibleSheaf.pullback i_O).obj ℒ_O ≅ InvertibleSheaf.trivial _)
    (u : A_Oˣ) (q : ℕ) (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤)) :
    bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O (htrivO ≪≫ trivialAutOfUnit u) q s₀ =
      cuspPointwiseAct k (fun c ↦ (σ_O u.1 c) ^ q)
        (bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O htrivO q s₀) := by
  let _ := cuspBdryModule k σ_O
  let M_O := ModuleCat.of A_O (C_pkSpace p k 𝔫 O)
  let N := tilde (R := .of A_O) M_O
  let e0' := htrivO ≪≫ trivialAutOfUnit u
  have hα : htrivO.symm ≪≫ e0' = trivialAutOfUnit u := by ext1; simp [e0']
  obtain ⟨φ, hφ_sc, htp⟩ :=
    tensorPowPushforwardIso_comp_trivAut i_O ℒ_O htrivO e0' q N
  rw [hα, trivAutUnit_trivialAutOfUnit u] at hφ_sc
  have hsc : unitEndScalar φ = (Scheme.ΓSpecIso (.of A_O)).inv (u.1 ^ q) := by
    rw [hφ_sc]
    change ((Scheme.ΓSpecIso (.of A_O)).inv u.1) ^ q = _
    rw [map_pow]
  let y₀ : Γ((Scheme.Modules.pushforward i_O).obj N, ⊤) :=
    ((sectionsFunctor ⊤).map
      ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O ≫
        (tensorPowPushforwardIso i_O ℒ_O htrivO q).hom.app N)).hom s₀
  let yN : Γ(N, ⊤) := y₀
  have hy' : (((sectionsFunctor ⊤).map
        ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O ≫
          (tensorPowPushforwardIso i_O ℒ_O e0' q).hom.app N)).hom s₀ : Γ(N, ⊤)) =
      (Scheme.ΓSpecIso (.of A_O)).inv (u.1 ^ q) • yN := by
    rw [htp, ← Category.assoc, Functor.map_comp]
    change (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i_O).map
      ((λ_ N).inv ≫ φ ▷ N ≫ (λ_ N).hom))).hom) y₀ = _
    rw [pushforward_map_app_top, leftUnitor_whiskerRight_app_top φ N yN, hsc]
  have hev1 : bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O e0' q s₀ =
      (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom
        (((sectionsFunctor ⊤).map
          ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O ≫
            (tensorPowPushforwardIso i_O ℒ_O e0' q).hom.app N)).hom s₀ : Γ(N, ⊤)) := rfl
  have hev0 : bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O htrivO q s₀ =
      (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom yN := rfl
  rw [hev1, hev0, hy', tilde_isoTop_inv_smul_inv M_O (u.1 ^ q) yN]
  change cuspPointwiseAct k (σ_O (u.1 ^ q)) _ = _
  refine congrArg (fun f ↦ cuspPointwiseAct k f _) (funext fun c ↦ ?_)
  simp [map_pow]

/-- Twisting `htrivO` by `trivialAutOfUnit u` multiplies `bdryEvalO` pointwise by
`(D.closedBoundary.σ_O u.1 ·) ^ q`. -/
theorem bdryEvalO_comp_trivialAutOfUnit [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (u : D.closedBoundary.A_Oˣ) (q : ℕ) (r : Fin D.hodge.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    bdryEvalO D hpos (htrivO ≪≫ trivialAutOfUnit u) q r s₀ =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (fun c ↦ (D.closedBoundary.σ_O u.1 c) ^ q)
        (bdryEvalO D hpos htrivO q r s₀) :=
  @bdryEvalO_gen_comp_trivialAutOfUnit F _ _ p 𝔫 L.E.O' D.closedBoundary.A_O _ _ _
    (quotient L.σY') Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) D.closedBoundary.iBdry_O
    D.closedBoundary.hiBdry_O D.closedBoundary.σ_O (2 * r.1 + 1 : ℤ)
    (D.cuspMap.φ_O hpos r) htrivO u q s₀

/-- **Main Absorption Theorem:** under mod-`p` cusp separation on `quotient L.σY'`, given ANY
`G_dia`-invariant cusp unit `u : CuspPUnramFin p 𝔫 → L.E.O'ˣ` (e.g. `tateU₀` or its ratio
against an initial trivialization `htrivO₀`), produces `htrivO` such that `bdryEvalO D hpos htrivO`
multiplies `bdryEvalO D hpos htrivO₀` pointwise by `(u c) ^ q`. -/
theorem exists_htrivO_absorbing_cuspUnit [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      D.sec c₁ (closedPoint L.E.O') ≠ D.sec c₂ (closedPoint L.E.O'))
    (htrivO₀ : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (u : CuspPUnramFin p 𝔫 → L.E.O'ˣ)
    (hu : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → u c₁ = u c₂) :
    ∃ htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _,
      ∀ hpos (q : ℕ) (r : Fin D.hodge.m)
        (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)),
        bdryEvalO D hpos htrivO q r s₀ =
          cuspPointwiseAct (2 * r.1 + 1 : ℤ) (fun c ↦ (u c : L.E.O') ^ q)
            (bdryEvalO D hpos htrivO₀ q r s₀) := by
  have _ : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  obtain ⟨u_A, hu_A⟩ := exists_bdryRing_unit_lift_of_diaInvariant D.closedBoundary hsep u hu
  refine ⟨htrivO₀ ≪≫ trivialAutOfUnit u_A, fun hpos q r s₀ ↦ ?_⟩
  rw [bdryEvalO_comp_trivialAutOfUnit D hpos htrivO₀ u_A q r s₀]
  refine congrArg (fun f ↦ cuspPointwiseAct (2 * r.1 + 1 : ℤ) f _) (funext fun c ↦ ?_)
  rw [hu_A c]

end TrivializationTwist

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
