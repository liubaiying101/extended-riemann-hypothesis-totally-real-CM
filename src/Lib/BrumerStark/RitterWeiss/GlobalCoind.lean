module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
import Mathlib.Tactic.Lemma

/-!
# Coinduction Counit and Free/Permutation Isomorphisms

Helper module for `Lib.BrumerStark.RitterWeiss.GlobalDiagram` providing the finite-index
coinduction counit `coindCounit`, its naturality, and the canonical isomorphisms
`coindLeftRegularIso` (`Coind_D^G ℤ[D] ≅ ℤ[G]`) and `coindTrivialIsoOfPretransitive`
(`Coind_{Stab(x₀)}^G ℤ ≅ ℤ[X]`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma rep_coind_hom_ext {D : Subgroup (GalG F H)} {M : Rep ℤ D} {N : Rep ℤ (GalG F H)}
    {f g : Rep.coind D.subtype M ⟶ N} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  Rep.hom_ext <| DFunLike.ext _ _ h

omit [IsGalois F H] in
open Classical in
def coindCounitTerm {D : Subgroup (GalG F H)} {M : Rep ℤ D}
    {N : Rep ℤ (GalG F H)} (φ : M ⟶ Rep.res D.subtype N)
    (f : Rep.coind D.subtype M) (q : Quotient (QuotientGroup.rightRel D)) : N.V :=
  Quotient.liftOn' q (fun g ↦ N.ρ g⁻¹ (φ.hom (f.1 g))) fun a b hab ↦ by
    have hd : b * a⁻¹ ∈ D := QuotientGroup.rightRel_apply.mp hab
    have hb : b = (⟨b * a⁻¹, hd⟩ : D).1 * a := by simp
    have hfb : f.1 b = M.ρ ⟨b * a⁻¹, hd⟩ (f.1 a) := by
      conv_lhs => rw [hb]
      exact f.2 ⟨b * a⁻¹, hd⟩ a
    rw [hfb, Rep.hom_comm_apply φ ⟨b * a⁻¹, hd⟩ (f.1 a)]
    change N.ρ a⁻¹ (φ.hom (f.1 a)) = N.ρ b⁻¹ (N.ρ (⟨b * a⁻¹, hd⟩ : D).1 (φ.hom (f.1 a)))
    rw [← mul_apply_eq_comp, ← map_mul]
    congr 1; simp

omit [IsGalois F H] in
open Classical in
def coindCounit {D : Subgroup (GalG F H)} {M : Rep ℤ D}
    {N : Rep ℤ (GalG F H)} (φ : M ⟶ Rep.res D.subtype N) : Rep.coind D.subtype M ⟶ N :=
  let φ_add : AddHom (Rep.coind D.subtype M) N :=
    { toFun := fun f ↦ ∑ q, coindCounitTerm F H φ f q
      map_add' := fun f₁ f₂ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        induction q using Quotient.inductionOn' with | _ g =>
        simp [coindCounitTerm, map_add] }
  let φ_lin : @LinearMap ℤ ℤ CommRing.toCommSemiring.toSemiring CommRing.toCommSemiring.toSemiring
      (RingHom.id ℤ) (Rep.coind D.subtype M) N
      (Rep.coind D.subtype M).hV1.toAddCommMonoid N.hV1.toAddCommMonoid
      (Rep.coind D.subtype M).hV2 N.hV2 :=
    @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) (Rep.coind D.subtype M) N
      (Rep.coind D.subtype M).hV1.toAddCommMonoid N.hV1.toAddCommMonoid
      (Rep.coind D.subtype M).hV2 N.hV2 φ_add fun r f ↦ by
      dsimp only [φ_add, RingHom.id_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn' with | _ g =>
      simp only [coindCounitTerm, Quotient.liftOn'_mk'', Submodule.coe_smul, Pi.smul_apply]
      erw [φ.hom.map_smul, (N.ρ g⁻¹).map_smul]; rfl
  @Rep.ofHom ℤ (GalG F H) _ _ (Rep.coind D.subtype M) N
      (Rep.coind D.subtype M).hV1 N.hV1 (Rep.coind D.subtype M).hV2 N.hV2
      (Rep.coind D.subtype M).ρ N.ρ <|
    @LinearMap.intertwiningMap_of_isIntertwiningMap ℤ (GalG F H) (Rep.coind D.subtype M) N _ _
        (Rep.coind D.subtype M).hV1.toAddCommMonoid N.hV1.toAddCommMonoid
        (Rep.coind D.subtype M).hV2 N.hV2 (Rep.coind D.subtype M).ρ N.ρ φ_lin fun h f ↦ by
          change (∑ q, coindCounitTerm F H φ ((Rep.coind D.subtype M).ρ h f) q) =
            N.ρ h (∑ q, coindCounitTerm F H φ f q)
          rw [map_sum]
          let eR : Quotient (QuotientGroup.rightRel D) ≃ Quotient (QuotientGroup.rightRel D) :=
            { toFun := Quotient.map' (· * h) fun a b hab ↦ by
                rw [QuotientGroup.rightRel_apply] at hab ⊢
                simpa using hab
              invFun := Quotient.map' (· * h⁻¹) fun a b hab ↦ by
                rw [QuotientGroup.rightRel_apply] at hab ⊢
                simpa using hab
              left_inv := fun q ↦ by induction q using Quotient.inductionOn' with | _ g => simp
              right_inv := fun q ↦ by induction q using Quotient.inductionOn' with | _ g => simp }
          refine Fintype.sum_equiv eR _ _ fun q ↦ ?_
          induction q using Quotient.inductionOn' with | _ g =>
          dsimp [eR, coindCounitTerm]
          change N.ρ g⁻¹ (φ.hom (f.1 (g * h))) = N.ρ h (N.ρ (g * h)⁻¹ (φ.hom (f.1 (g * h))))
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, mul_inv_cancel_left]

omit [IsGalois F H] in
open Classical in
lemma coindCounit_naturality {D : Subgroup (GalG F H)} {M : Rep ℤ D}
    {N₁ N₂ : Rep ℤ (GalG F H)} (φ : M ⟶ Rep.res D.subtype N₁) (ψ : N₁ ⟶ N₂) :
    coindCounit F H (φ ≫ (Rep.resFunctor D.subtype).map ψ) = coindCounit F H φ ≫ ψ := by
  refine rep_coind_hom_ext F H fun f ↦ ?_
  change (∑ q, coindCounitTerm F H (φ ≫ (Rep.resFunctor D.subtype).map ψ) f q) =
    ψ.hom (∑ q, coindCounitTerm F H φ f q)
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using Quotient.inductionOn' with | _ g =>
  exact (Rep.hom_comm_apply ψ g⁻¹ (φ.hom (f.1 g))).symm

omit [IsGalois F H] in
open Classical in
lemma coindCounit_precomp {D : Subgroup (GalG F H)} {M₁ M₂ : Rep ℤ D}
    {N : Rep ℤ (GalG F H)} (α : M₁ ⟶ M₂) (φ : M₂ ⟶ Rep.res D.subtype N) :
    (Rep.coindFunctor ℤ D.subtype).map α ≫ coindCounit F H φ = coindCounit F H (α ≫ φ) := by
  refine rep_coind_hom_ext F H fun f ↦ ?_
  change (∑ q, coindCounitTerm F H φ ((Rep.coindFunctor ℤ D.subtype |>.map α).hom f) q) =
    ∑ q, coindCounitTerm F H (α ≫ φ) f q
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using Quotient.inductionOn' with | _ g => rfl

omit [IsGalois F H] in
open Classical in
def coindSingle {D : Subgroup (GalG F H)} (M : Rep ℤ D) (m : M.V) :
    Rep.coind D.subtype M :=
  ⟨fun g ↦ if hg : g ∈ D then M.ρ ⟨g, hg⟩ m else 0, fun d g ↦ by
    dsimp only
    by_cases h₂ : g ∈ D
    · simp [D.mul_mem d.2 h₂, h₂, ← mul_apply_eq_comp, ← map_mul]; rfl
    · simp [mt (D.mul_mem_cancel_left d.2).mp h₂, h₂]⟩

omit [IsGalois F H] in
open Classical in
lemma coindCounit_coindSingle {D : Subgroup (GalG F H)} {M : Rep ℤ D}
    {N : Rep ℤ (GalG F H)} (φ : M ⟶ Rep.res D.subtype N) (m : M.V) :
    (coindCounit F H φ).hom (coindSingle F H M m) = φ.hom m := by
  dsimp [coindCounit]
  rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel D) 1)]
  · change N.ρ (1 : GalG F H)⁻¹ (φ.hom (if hg : (1 : GalG F H) ∈ D then M.ρ ⟨1, hg⟩ m else 0)) = φ.hom m
    simp [D.one_mem]
    change φ.hom (M.ρ 1 m) = φ.hom m; simp
  · intro q _ hq
    induction q using Quotient.inductionOn' with | _ g =>
    have hng : g ∉ D := fun hg ↦ hq <| Quotient.sound <| by
      change (QuotientGroup.rightRel D) g 1
      rw [QuotientGroup.rightRel_apply]
      simpa using hg
    change N.ρ g⁻¹ (φ.hom (if hg : g ∈ D then M.ρ ⟨g, hg⟩ m else 0)) = 0
    simp [hng]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [IsGalois F H] in
lemma mem_range_coindCounit {D : Subgroup (GalG F H)} {M : Rep ℤ D} {N : Rep ℤ (GalG F H)}
    (φ : M ⟶ Rep.res D.subtype N) (m : M.V) :
    ∃ x : (Rep.coind D.subtype M).V, (coindCounit F H φ).hom x = φ.hom m :=
  ⟨coindSingle F H M m, coindCounit_coindSingle F H φ m⟩

def coindLeftRegularIso (D : Subgroup (GalG F H)) :
    Rep.coind D.subtype (Rep.leftRegular ℤ D) ≅ Rep.leftRegular ℤ (GalG F H) := by
  classical
  let fwd : Rep.coind D.subtype (Rep.leftRegular ℤ D) ⟶ Rep.leftRegular ℤ (GalG F H) :=
    coindCounit F H (leftRegularMap D.subtype)
  let inv : Rep.leftRegular ℤ (GalG F H) ⟶ Rep.coind D.subtype (Rep.leftRegular ℤ D) :=
    Rep.leftRegularHom _ (coindSingle F H (Rep.leftRegular ℤ D) (MonoidAlgebra.single (1 : D) (1 : ℤ)))
  refine ⟨fwd, inv, rep_coind_hom_ext F H fun f ↦ Subtype.ext <| funext fun h ↦ ?_,
    (Rep.leftRegularHomEquiv (Rep.leftRegular ℤ (GalG F H))).injective ?_⟩
  · have hsum : ∀ (s : Finset (Quotient (QuotientGroup.rightRel D)))
        (Φ : Quotient (QuotientGroup.rightRel D) → Rep.coind D.subtype (Rep.leftRegular ℤ D)) (h : GalG F H),
        (∑ q ∈ s, Φ q).1 h = ∑ q ∈ s, (Φ q).1 h := by
      intro s Φ h
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
    change (inv.hom (∑ q, coindCounitTerm F H (leftRegularMap D.subtype) f q)).1 h = f.1 h
    rw [map_sum, hsum]
    rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel D) h)]
    · set q := Quotient.mk (QuotientGroup.rightRel D) h
      set g := q.out
      rw [(Quotient.out_eq q).symm]
      change (inv.hom ((Rep.leftRegular ℤ (GalG F H)).ρ g⁻¹ ((leftRegularMap D.subtype).hom (f.1 g)))).1 h = f.1 h
      have hcomm := congrArg (fun z : Rep.coind D.subtype (Rep.leftRegular ℤ D) ↦ z.1 h)
        (Rep.hom_comm_apply inv g⁻¹ ((leftRegularMap D.subtype).hom (f.1 g)))
      refine hcomm.trans ?_
      change (inv.hom (MonoidAlgebra.mapDomain D.subtype (f.1 g))).1 (h * g⁻¹) = f.1 h
      have hgD : h * g⁻¹ ∈ D := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
      have hmap : ∀ y : MonoidAlgebra ℤ D,
          (inv.hom (MonoidAlgebra.mapDomain D.subtype y)).1 (h * g⁻¹) =
            (Rep.leftRegular ℤ D).ρ ⟨h * g⁻¹, hgD⟩ y := by
        intro y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [MonoidAlgebra.mapDomain_add, map_add, map_add]
          exact congrArg₂ (· + ·) ha hb
        | single d r =>
          have hs (k : GalG F H) : MonoidAlgebra.single k r = r • MonoidAlgebra.single k (1 : ℤ) := by
            ext; simp [Finsupp.single_apply]
          have hsD : MonoidAlgebra.single d r = r • MonoidAlgebra.single d (1 : ℤ) := by
            ext; simp [Finsupp.single_apply]
          rw [MonoidAlgebra.mapDomain_single, hs, hsD, map_smul, map_smul, Rep.leftRegularHom_hom_single]
          simp only [one_smul]
          change (r • ((Rep.coind D.subtype (Rep.leftRegular ℤ D)).ρ (d : GalG F H)
            (coindSingle F H (Rep.leftRegular ℤ D) (MonoidAlgebra.single 1 1)))).1 (h * g⁻¹) =
              r • ((Rep.leftRegular ℤ D).ρ ⟨h * g⁻¹, hgD⟩ (MonoidAlgebra.single d 1))
          have hd : (h * g⁻¹) * (d : GalG F H) ∈ D := D.mul_mem hgD d.2
          change r • (if hk : h * g⁻¹ * d.1 ∈ D then
            (Rep.leftRegular ℤ D).ρ ⟨h * g⁻¹ * d.1, hk⟩ (MonoidAlgebra.single 1 1) else 0) = _
          simp only [hd, ↓reduceDIte]
          congr 1
          rw [Representation.ofMulAction_single, Representation.ofMulAction_single, smul_eq_mul, mul_one]
          exact congrArg (fun u : D ↦ MonoidAlgebra.single u (1 : ℤ)) (Subtype.ext rfl)
      rw [hmap, ← f.2 ⟨h * g⁻¹, hgD⟩ g]; simp
    · intro q _ hq
      induction q using Quotient.inductionOn' with | _ g =>
      have hng : h * g⁻¹ ∉ D := fun hg ↦ hq <| Quotient.sound <| QuotientGroup.rightRel_apply.mpr hg
      change (inv.hom ((Rep.leftRegular ℤ (GalG F H)).ρ g⁻¹ ((leftRegularMap D.subtype).hom (f.1 g)))).1 h = 0
      have hcomm := congrArg (fun z : Rep.coind D.subtype (Rep.leftRegular ℤ D) ↦ z.1 h)
        (Rep.hom_comm_apply inv g⁻¹ ((leftRegularMap D.subtype).hom (f.1 g)))
      refine hcomm.trans ?_
      change (inv.hom (MonoidAlgebra.mapDomain D.subtype (f.1 g))).1 (h * g⁻¹) = 0
      generalize f.1 g = y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [MonoidAlgebra.mapDomain_add, map_add]
        exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
      | single d r =>
        have hs : MonoidAlgebra.single (D.subtype d) r = r • MonoidAlgebra.single (D.subtype d) (1 : ℤ) := by
          ext; simp [Finsupp.single_apply]
        rw [MonoidAlgebra.mapDomain_single, hs, map_smul, Rep.leftRegularHom_hom_single]
        simp only [one_smul]
        change r • (if hk : h * g⁻¹ * d.1 ∈ D then
          (Rep.leftRegular ℤ D).ρ ⟨h * g⁻¹ * d.1, hk⟩ (MonoidAlgebra.single 1 1) else 0) = 0
        have hngd : h * g⁻¹ * d.1 ∉ D := fun hd ↦ hng ((D.mul_mem_cancel_right d.2).mp hd)
        simp [hngd]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · change fwd.hom (inv.hom (MonoidAlgebra.single (1 : GalG F H) (1 : ℤ))) = MonoidAlgebra.single 1 1
    rw [Rep.leftRegularHom_hom_single]; erw [one_smul]
    exact (coindCounit_coindSingle F H (leftRegularMap D.subtype) _).trans (by simp [leftRegularMap])

def coindTrivialIsoOfPretransitive (X : Type) [MulAction (GalG F H) X]
    [MulAction.IsPretransitive (GalG F H) X] (x₀ : X) :
    Rep.coind (MulAction.stabilizer (GalG F H) x₀).subtype
      (Rep.trivial ℤ (MulAction.stabilizer (GalG F H) x₀) ℤ) ≅ Rep.ofMulAction ℤ (GalG F H) X := by
  classical
  let D := MulAction.stabilizer (GalG F H) x₀
  let φ : Rep.trivial ℤ D ℤ ⟶ Rep.res D.subtype (Rep.ofMulAction ℤ (GalG F H) X) :=
    Rep.ofHom ⟨LinearMap.toSpanSingleton ℤ _ (MonoidAlgebra.single x₀ 1), fun d ↦ LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Representation.trivial_apply, map_smul]
      rw [MonoidHom.comp_apply, Representation.ofMulAction_single, D.coe_subtype, MulAction.mem_stabilizer_iff.mp d.2]⟩
  let fwd : Rep.coind D.subtype (Rep.trivial ℤ D ℤ) ⟶ Rep.ofMulAction ℤ (GalG F H) X :=
    coindCounit F H φ
  let invHom : MonoidAlgebra ℤ X →ₗ[ℤ] (Rep.coind D.subtype (Rep.trivial ℤ D ℤ)).V :=
    (MonoidAlgebra.basis X ℤ).constr ℤ fun x ↦
      ⟨fun g ↦ if g • x = x₀ then 1 else 0, fun d g ↦ by
        dsimp only
        change (if (d.1 * g) • x = x₀ then (1 : ℤ) else 0) = if g • x = x₀ then 1 else 0
        rw [mul_smul]
        by_cases hg : g • x = x₀
        · simp [hg, MulAction.mem_stabilizer_iff.mp d.2]
        · have hdg : d.1 • (g • x) ≠ x₀ := fun h ↦ hg <| by
            have := congrArg (d.1⁻¹ • ·) h
            simpa [MulAction.mem_stabilizer_iff.mp (D.inv_mem d.2)] using this
          simp [hg, hdg]⟩
  let inv : Rep.ofMulAction ℤ (GalG F H) X ⟶ Rep.coind D.subtype (Rep.trivial ℤ D ℤ) :=
    Rep.ofHom ⟨invHom, fun h ↦ (MonoidAlgebra.basis X ℤ).ext fun x ↦ Subtype.ext <| funext fun g ↦ by
      have h1 : (invHom ∘ₗ (Representation.ofMulAction ℤ (GalG F H) X) h) (MonoidAlgebra.basis X ℤ x) =
          invHom (MonoidAlgebra.basis X ℤ (h • x)) := by
        erw [LinearMap.comp_apply, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
          ← MonoidAlgebra.basis_apply]
      have h2 : (((Representation.coind D.subtype (Rep.trivial ℤ D ℤ).ρ) h ∘ₗ invHom)
          (MonoidAlgebra.basis X ℤ x)).1 g = (invHom (MonoidAlgebra.basis X ℤ x)).1 (g * h) := rfl
      rw [h1, h2]
      simp only [invHom, Module.Basis.constr_basis, mul_smul]⟩
  refine ⟨fwd, inv, rep_coind_hom_ext F H fun f ↦ Subtype.ext <| funext fun h ↦ ?_,
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| (MonoidAlgebra.basis X ℤ).ext fun x ↦ ?_⟩
  · have hsum : ∀ (s : Finset (Quotient (QuotientGroup.rightRel D)))
        (Φ : Quotient (QuotientGroup.rightRel D) → Rep.coind D.subtype (Rep.trivial ℤ D ℤ)) (h : GalG F H),
        (∑ q ∈ s, Φ q).1 h = ∑ q ∈ s, (Φ q).1 h := by
      intro s Φ h
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
    change (invHom (∑ q, coindCounitTerm F H φ f q)).1 h = f.1 h
    rw [map_sum, hsum]
    rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel D) h)]
    · set q := Quotient.mk (QuotientGroup.rightRel D) h
      set g := q.out
      have hgD : h * g⁻¹ ∈ D := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
      have hterm : coindCounitTerm F H φ f q = f.1 g • MonoidAlgebra.single (g⁻¹ • x₀) (1 : ℤ) := by
        rw [(Quotient.out_eq q).symm]
        change (Rep.ofMulAction ℤ (GalG F H) X).ρ g⁻¹ (f.1 g • MonoidAlgebra.single x₀ (1 : ℤ)) = _
        simp [Representation.ofMulAction_single]
      rw [hterm, map_smul, ← MonoidAlgebra.basis_apply]
      dsimp only [invHom]
      rw [Module.Basis.constr_basis]
      change f.1 g • (if h • (g⁻¹ • x₀) = x₀ then (1 : ℤ) else 0) = f.1 h
      have hsm : h • (g⁻¹ • x₀) = x₀ := by
        rw [← mul_smul]; exact MulAction.mem_stabilizer_iff.mp hgD
      simp only [hsm, ↓reduceIte, smul_eq_mul, mul_one]
      have hf := f.2 ⟨h * g⁻¹, hgD⟩ g
      change f.1 (h * g⁻¹ * g) = f.1 g at hf
      simp only [inv_mul_cancel_right] at hf
      exact hf.symm
    · intro q _ hq
      induction q using Quotient.inductionOn' with | _ g =>
      have hng : h * g⁻¹ ∉ D := fun hg ↦ hq <| Quotient.sound <| QuotientGroup.rightRel_apply.mpr hg
      have hterm : coindCounitTerm F H φ f (Quotient.mk (QuotientGroup.rightRel D) g) =
          f.1 g • MonoidAlgebra.single (g⁻¹ • x₀) (1 : ℤ) := by
        change (Rep.ofMulAction ℤ (GalG F H) X).ρ g⁻¹ (f.1 g • MonoidAlgebra.single x₀ (1 : ℤ)) = _
        simp [Representation.ofMulAction_single]
      rw [hterm, map_smul, ← MonoidAlgebra.basis_apply]
      dsimp only [invHom]
      rw [Module.Basis.constr_basis]
      change f.1 g • (if h • (g⁻¹ • x₀) = x₀ then (1 : ℤ) else 0) = 0
      have hnsm : h • (g⁻¹ • x₀) ≠ x₀ := fun hs ↦ hng (by change (h * g⁻¹) • x₀ = x₀; rw [mul_smul]; exact hs)
      simp [hnsm]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq (GalG F H) x x₀
    change (∑ q, coindCounitTerm F H φ (invHom (MonoidAlgebra.basis X ℤ x)) q) = MonoidAlgebra.single x 1
    rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel D) g₀)]
    · set q := Quotient.mk (QuotientGroup.rightRel D) g₀
      set g := q.out
      have hg : g • x = x₀ := by
        have hd : g₀ * g⁻¹ ∈ D := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
        have hinv : (g₀ * g⁻¹)⁻¹ ∈ D := D.inv_mem hd
        calc g • x = g • (g₀⁻¹ • x₀) := by rw [← hg₀, inv_smul_smul]
          _ = (g₀ * g⁻¹)⁻¹ • x₀ := by rw [mul_inv_rev, inv_inv, mul_smul]
          _ = x₀ := MulAction.mem_stabilizer_iff.mp hinv
      rw [(Quotient.out_eq q).symm]
      change (Rep.ofMulAction ℤ (GalG F H) X).ρ g⁻¹
        (((invHom (MonoidAlgebra.basis X ℤ x)).1 g) • MonoidAlgebra.single x₀ (1 : ℤ)) =
          MonoidAlgebra.single x 1
      simp only [invHom, Module.Basis.constr_basis, hg, ↓reduceIte, one_smul,
        Representation.ofMulAction_single, inv_smul_eq_iff.mpr hg.symm]
    · intro q _ hq
      induction q using Quotient.inductionOn' with | _ g =>
      have hng : g • x ≠ x₀ := fun hg ↦ hq <| Quotient.sound <| by
        change (QuotientGroup.rightRel D) g g₀
        rw [QuotientGroup.rightRel_apply]
        change (g₀ * g⁻¹) • x₀ = x₀
        conv_lhs => rw [mul_smul, ← hg, inv_smul_smul, hg₀]
      change (Rep.ofMulAction ℤ (GalG F H) X).ρ g⁻¹
        (((invHom (MonoidAlgebra.basis X ℤ x)).1 g) • MonoidAlgebra.single x₀ (1 : ℤ)) = 0
      simp only [invHom, Module.Basis.constr_basis, hng, ↓reduceIte, zero_smul, map_zero]
    · intro hi; exact absurd (Finset.mem_univ _) hi

end Lib.BrumerStark.RitterWeiss
