module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.RepresentationTheory.Pi.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi
import TauCeti.RepresentationTheory.Homological.TateCohomology.Shapiro

/-!
# Induction–Coinduction Isomorphism, Mackey Decomposition, and Cohomological Triviality

For a finite group `G` and subgroups `D, T ≤ G`:

1. `indIsoCoind`: `Ind_D^G M ≅ Coind_D^G M` (packaging Mathlib's `Rep.indCoindIso`).
2. `mackeyResCoindIso`: Mackey decomposition of `Res_T (Coind_D^G M)` as a finite product over
   double cosets `c ∈ D \ G / T` of representations coinduced from `T ∩ g⁻¹ D g`.
3. `isZero_res_coind_of_isZero_res`: if `M : Rep k D` is cohomologically trivial on all subgroups
   of `D`, then `Coind_D^G M` (and `Ind_D^G M`) is cohomologically trivial on all subgroups of `G`,
   proved via Mackey decomposition, positive-degree Shapiro (`coindIsoPos`), and Tate's criterion
   (`isZero_of_forall_isPGroup`) with **no cyclicity assumption on `G`**.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace Lib.BrumerStark.RitterWeiss

variable {k G : Type u} [CommRing k] [Group G]

/-- For a finite group `G` and any subgroup `S ≤ G`, induction and coinduction agree:
`Ind_S^G M ≅ Coind_S^G M`. -/
def indIsoCoind [Finite G] (S : Subgroup G) (M : Rep k S) :
    Rep.ind S.subtype M ≅ Rep.coind S.subtype M :=
  open scoped Classical in
  Rep.indCoindIso M

section Mackey

variable (D T : Subgroup G)

/-- The stabilizer subgroup `T_g = {t ∈ T | g * t * g⁻¹ ∈ D}` appearing in the Mackey formula for
`Res_T (Coind_D^G M)` at double coset representative `g : G`. -/
def mackeySubgroup (g : G) : Subgroup T where
  carrier := {t : T | g * (t : G) * g⁻¹ ∈ D}
  mul_mem' {t₁ t₂} h₁ h₂ := by
    have : g * ((t₁ * t₂ : T) : G) * g⁻¹ = (g * t₁ * g⁻¹) * (g * t₂ * g⁻¹) := by
      simp [mul_assoc]
    rw [Set.mem_ofPred_eq, this]
    exact D.mul_mem h₁ h₂
  one_mem' := by simp
  inv_mem' {t} ht := by
    have : g * ((t⁻¹ : T) : G) * g⁻¹ = (g * t * g⁻¹)⁻¹ := by
      simp [mul_assoc]
    rw [Set.mem_ofPred_eq, this]
    exact D.inv_mem ht

/-- The conjugation homomorphism `T_g →* D`, `t ↦ g * t * g⁻¹`. -/
def mackeyConjHom (g : G) : mackeySubgroup D T g →* D where
  toFun t := ⟨g * (t.1 : G) * g⁻¹, t.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' t₁ t₂ := Subtype.ext (by simp [mul_assoc])

/-- The conjugate restriction `(g* M)` of `M : Rep k D` to `T_g = mackeySubgroup D T g`. -/
abbrev mackeyConjRep (g : G) (M : Rep k D) : Rep k (mackeySubgroup D T g) :=
  Rep.res (mackeyConjHom D T g) M

/-- The single-double-coset evaluation morphism
`Res_T (Coind_D^G M) ⟶ Coind_{T_g}^T (mackeyConjRep D T g M)` sending `f` to `t ↦ f (g * t)`. -/
def mackeyComponent (g : G) (M : Rep k D) :
    Rep.res T.subtype (Rep.coind D.subtype M) ⟶
      Rep.coind (mackeySubgroup D T g).subtype (mackeyConjRep D T g M) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    { toFun := fun f ↦
        ⟨fun t ↦ f.val (g * t), fun s t ↦ by
          have h := f.property (mackeyConjHom D T g s) (g * t)
          simpa [mackeyConjHom, mul_assoc] using h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun t f ↦ Subtype.ext <| funext fun t' ↦ by
      change f.val (g * t' * t) = f.val (g * (t' * t))
      rw [mul_assoc]

/-- The Mackey map from `Res_T (Coind_D^G M)` to the product over double cosets `D \ G / T`. -/
def mackeyMap (M : Rep k D) :
    Rep.res T.subtype (Rep.coind D.subtype M) ⟶
      Rep.pi (fun c : DoubleCoset.Quotient (D : Set G) (T : Set G) ↦
        Rep.coind (mackeySubgroup D T c.out).subtype (mackeyConjRep D T c.out M)) :=
  Rep.piLift (fun c ↦ mackeyComponent D T c.out M)

private theorem mackey_well_defined (M : Rep k D) (g : G)
    (F : Rep.coind (mackeySubgroup D T g).subtype (mackeyConjRep D T g M))
    {d₁ d₂ : D} {t₁ t₂ : T} (h : (d₁ : G) * g * t₁ = (d₂ : G) * g * t₂) :
    M.ρ d₁ (F.val t₁) = M.ρ d₂ (F.val t₂) := by
  have hconj_eq : g * ((t₂ : G) * (t₁ : G)⁻¹) * g⁻¹ = (d₂ : G)⁻¹ * d₁ := by
    calc g * ((t₂ : G) * (t₁ : G)⁻¹) * g⁻¹
        = (d₂ : G)⁻¹ * ((d₂ : G) * g * t₂) * (t₁ : G)⁻¹ * g⁻¹ := by group
      _ = (d₂ : G)⁻¹ * ((d₁ : G) * g * t₁) * (t₁ : G)⁻¹ * g⁻¹ := by rw [h]
      _ = (d₂ : G)⁻¹ * d₁ := by group
  have hs : t₂ * t₁⁻¹ ∈ mackeySubgroup D T g := by
    change g * ((t₂ * t₁⁻¹ : T) : G) * g⁻¹ ∈ D
    simpa [hconj_eq] using D.mul_mem (D.inv_mem d₂.2) d₁.2
  have hcov := F.property ⟨t₂ * t₁⁻¹, hs⟩ t₁
  have ht : ((⟨t₂ * t₁⁻¹, hs⟩ : mackeySubgroup D T g) : T) * t₁ = t₂ := by simp
  rw [Subgroup.coe_subtype, ht] at hcov
  change F.val t₂ = M.ρ (mackeyConjHom D T g ⟨t₂ * t₁⁻¹, hs⟩) (F.val t₁) at hcov
  have hconj : mackeyConjHom D T g ⟨t₂ * t₁⁻¹, hs⟩ = d₂⁻¹ * d₁ :=
    Subtype.ext (by simpa [mackeyConjHom] using hconj_eq)
  rw [hcov, hconj, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

/-- **Mackey decomposition** for coinduced representations: `mackeyMap` is bijective, hence an
isomorphism `Res_T (Coind_D^G M) ≅ ∏_{c ∈ D \ G / T} Coind_{T_c}^T (c* M)`. -/
theorem bijective_mackeyMap (M : Rep k D) :
    Function.Bijective (mackeyMap D T M).hom := by
  constructor
  · intro f₁ f₂ h
    ext x
    let c := DoubleCoset.mk D T x
    obtain ⟨d, hd, t, ht, hx⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' c)
    have hcomp : f₁.val (c.out * t) = f₂.val (c.out * t) := by
      have h1 := congrArg (fun F ↦ (F c).val ⟨t, ht⟩) h
      rw [mackeyMap, Rep.piLift_hom_apply, Rep.piLift_hom_apply] at h1
      exact h1
    calc f₁.val x = f₁.val ((⟨d, hd⟩ : D) * (c.out * t)) := by rw [hx, mul_assoc]
      _ = M.ρ ⟨d, hd⟩ (f₁.val (c.out * t)) := f₁.property ⟨d, hd⟩ (c.out * t)
      _ = M.ρ ⟨d, hd⟩ (f₂.val (c.out * t)) := by rw [hcomp]
      _ = f₂.val ((⟨d, hd⟩ : D) * (c.out * t)) := (f₂.property ⟨d, hd⟩ (c.out * t)).symm
      _ = f₂.val x := by rw [hx, mul_assoc]
  · intro F
    have hF : ∀ {c₁ c₂ : DoubleCoset.Quotient (D : Set G) (T : Set G)},
        c₁ = c₂ → ∀ t : T, (F c₁).val t = (F c₂).val t := by
      rintro _ _ rfl _; rfl
    have h_ex (x : G) : ∃ d : D, ∃ t : T, x = (d : G) * (DoubleCoset.mk D T x).out * t := by
      obtain ⟨d, hd, t, ht, hx⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk D T x))
      exact ⟨⟨d, hd⟩, ⟨t, ht⟩, hx⟩
    let d_of (x : G) : D := (h_ex x).choose
    let t_of (x : G) : T := (h_ex x).choose_spec.choose
    have hx_eq (x : G) : x = (d_of x : G) * (DoubleCoset.mk D T x).out * t_of x :=
      (h_ex x).choose_spec.choose_spec
    let f : Rep.res T.subtype (Rep.coind D.subtype M) :=
      ⟨fun x ↦ M.ρ (d_of x) ((F (DoubleCoset.mk D T x)).val (t_of x)), fun d x ↦ by
        have hmk : DoubleCoset.mk D T ((d : G) * x) = DoubleCoset.mk D T x :=
          DoubleCoset.mk_mem_mul d x
        have heq : (d_of ((d : G) * x) : G) * (DoubleCoset.mk D T x).out * t_of ((d : G) * x) =
            ((d * d_of x : D) : G) * (DoubleCoset.mk D T x).out * t_of x := by
          calc (d_of ((d : G) * x) : G) * (DoubleCoset.mk D T x).out * t_of ((d : G) * x)
              = (d_of ((d : G) * x) : G) * (DoubleCoset.mk D T ((d : G) * x)).out *
                  t_of ((d : G) * x) := by rw [hmk]
            _ = (d : G) * x := (hx_eq ((d : G) * x)).symm
            _ = (d : G) * ((d_of x : G) * (DoubleCoset.mk D T x).out * t_of x) := by rw [← hx_eq x]
            _ = ((d * d_of x : D) : G) * (DoubleCoset.mk D T x).out * t_of x := by
                simp [mul_assoc]
        have hwd := mackey_well_defined D T M (DoubleCoset.mk D T x).out
          (F (DoubleCoset.mk D T x)) heq
        dsimp only [Subgroup.coe_subtype]
        rw [hF hmk]
        simpa [map_mul] using hwd⟩
    refine ⟨f, ?_⟩
    ext c t
    have hmk : DoubleCoset.mk D T (c.out * (t : G)) = c := by
      rw [DoubleCoset.mk_mul_mem, DoubleCoset.out_eq']
    have heq : (d_of (c.out * (t : G)) : G) * c.out * t_of (c.out * (t : G)) =
        ((1 : D) : G) * c.out * t := by
      calc (d_of (c.out * (t : G)) : G) * c.out * t_of (c.out * (t : G))
          = (d_of (c.out * (t : G)) : G) * (DoubleCoset.mk D T (c.out * (t : G))).out *
              t_of (c.out * (t : G)) := by rw [hmk]
        _ = c.out * (t : G) := (hx_eq (c.out * (t : G))).symm
        _ = ((1 : D) : G) * c.out * t := by simp
    have hwd := mackey_well_defined D T M c.out (F c) heq
    rw [mackeyMap, Rep.piLift_hom_apply]
    change M.ρ (d_of (c.out * (t : G))) ((F (DoubleCoset.mk D T (c.out * (t : G)))).val
      (t_of (c.out * (t : G)))) = (F c).val t
    rw [hF hmk]
    simpa using hwd

/-- The Mackey decomposition isomorphism `Res_T (Coind_D^G M) ≅ ∏_{c ∈ D \ G / T} Coind_{T_c}^T (c* M)`. -/
def mackeyResCoindIso (M : Rep k D) :
    Rep.res T.subtype (Rep.coind D.subtype M) ≅
      Rep.pi (fun c : DoubleCoset.Quotient (D : Set G) (T : Set G) ↦
        Rep.coind (mackeySubgroup D T c.out).subtype (mackeyConjRep D T c.out M)) :=
  Rep.mkIso
    { toLinearEquiv := LinearEquiv.ofBijective (mackeyMap D T M).hom.toLinearMap
        (bijective_mackeyMap D T M)
      isIntertwining' := fun t ↦ LinearMap.ext fun f ↦
        Rep.hom_comm_apply (mackeyMap D T M) t f }

end Mackey

section CohomologicalTriviality

/-- For a subgroup `D ≤ G` of a finite group `G`, if `M : Rep k D` has vanishing Tate cohomology
on every subgroup of `D` in positive degrees `1` and `2`, then `Res_T (Coind_D^G M)` has vanishing
Tate cohomology in positive degrees `n > 0` for every subgroup `T ≤ G`. -/
theorem isZero_tateCohomology_pos_res_coind [Finite G] (D : Subgroup G) (M : Rep k D)
    (hM : ∀ (U : Subgroup D) [Fintype U] (n : ℕ) [NeZero n],
      IsZero (tateCohomology (Rep.res U.subtype M) n))
    (T : Subgroup G) [Fintype T] (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (Rep.res T.subtype (Rep.coind D.subtype M)) n) := by
  refine IsZero.of_iso ?_ ((tateCohomologyFunctor (n : ℤ)).mapIso (mackeyResCoindIso D T M))
  have hzero (c : DoubleCoset.Quotient (D : Set G) (T : Set G)) :
      IsZero (tateCohomology (Rep.coind (mackeySubgroup D T c.out).subtype
        (mackeyConjRep D T c.out M)) n) := by
    have := Fintype.ofFinite (mackeySubgroup D T c.out)
    let U := (mackeyConjHom D T c.out).range
    have := Fintype.ofFinite U
    have hinj : Function.Injective (mackeyConjHom D T c.out) := by
      intro t₁ t₂ h
      have h' : c.out * (t₁.1 : G) * c.out⁻¹ = c.out * (t₂.1 : G) * c.out⁻¹ :=
        congrArg (fun x : D ↦ (x : G)) h
      exact Subtype.ext (Subtype.ext (by simpa using h'))
    let e : mackeySubgroup D T c.out ≃* U :=
      MulEquiv.ofBijective (mackeyConjHom D T c.out).rangeRestrict
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
          (mackeyConjHom D T c.out).rangeRestrict_surjective⟩
    have he : (mackeyConjRep D T c.out M).ρ.IsIntertwiningMap
        ((Rep.res U.subtype M).ρ.comp (e : mackeySubgroup D T c.out →* U))
        ((LinearEquiv.refl k M.V : M.V ≃ₗ[k] M.V) : M.V →ₗ[k] M.V) :=
      ⟨fun _ _ ↦ rfl⟩
    exact (hM U n).of_iso (TauCeti.TateCohomology.coindIsoPos
      (mackeySubgroup D T c.out) (mackeyConjRep D T c.out M) n ≪≫
      TauCeti.TateCohomology.mapIso he (n : ℤ))
  have (c : DoubleCoset.Quotient (D : Set G) (T : Set G)) :=
    ModuleCat.subsingleton_of_isZero (hzero c)
  have := (TauCeti.TateCohomology.linearEquivPi (fun c : DoubleCoset.Quotient (D : Set G) (T : Set G) ↦
    Rep.coind (mackeySubgroup D T c.out).subtype (mackeyConjRep D T c.out M)) n).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **Cohomological triviality of `Coind_D^G M` (no cyclicity on `G`).** If `M : Rep k D` is
cohomologically trivial on all subgroups of `D`, then `Coind_D^G M` is cohomologically trivial on
all subgroups of `G` in all integer degrees `n : ℤ`. -/
theorem isZero_res_coind_of_isZero_res [Finite G] (D : Subgroup G) (M : Rep k D)
    (hM : ∀ (U : Subgroup D) [Fintype U] (n : ℤ),
      IsZero (tateCohomology (Rep.res U.subtype M) n))
    (S : Subgroup G) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (Rep.coind D.subtype M)) n) :=
  TauCeti.TateCohomology.isZero_of_forall_isPGroup (Rep.coind D.subtype M) (q := 1)
    (fun _ _ T _ _ ↦ isZero_tateCohomology_pos_res_coind D M (fun U _ m _ ↦ hM U m) T 1)
    (fun _ _ T _ _ ↦ isZero_tateCohomology_pos_res_coind D M (fun U _ m _ ↦ hM U m) T 2)
    S n

/-- **Cohomological triviality of `Ind_D^G M` (no cyclicity on `G`).** -/
theorem isZero_res_ind_of_isZero_res [Finite G] (D : Subgroup G) (M : Rep k D)
    (hM : ∀ (U : Subgroup D) [Fintype U] (n : ℤ),
      IsZero (tateCohomology (Rep.res U.subtype M) n))
    (S : Subgroup G) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (Rep.ind D.subtype M)) n) :=
  (isZero_res_coind_of_isZero_res D M hM S n).of_iso
    ((tateCohomologyFunctor n).mapIso ((Rep.resFunctor S.subtype).mapIso (indIsoCoind D M)))

end CohomologicalTriviality

end Lib.BrumerStark.RitterWeiss
