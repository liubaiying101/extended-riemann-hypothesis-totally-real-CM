module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Representation-Theoretic & Exactness Helpers for `GlobalDiagram`

Helper module providing Jordan's subgroup-covering lemma (`jordan_eq_top`), `resLeftRegularIso`,
`rightMulLeftRegular`, short-exactness preservation for `Rep.coindFunctor`, `biprod`, `Rep.pi`,
and `Rep.resFunctor`, `sumPi`, `biprodIsoPi`, and augmentation-ideal surjectivity
(`epi_sum_coindAugIdeal`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

lemma jordan_eq_top {G : Type} [Group G] [Fintype G] (K : Subgroup G)
    (hcov : ∀ g : G, ∃ h : G, h⁻¹ * g * h ∈ K) : K = ⊤ := by
  classical
  by_contra hK
  have hlt : 1 < K.index := Nat.one_lt_iff_ne_zero_and_ne_one.2
    ⟨K.index_ne_zero, fun h ↦ hK (Subgroup.index_eq_one.mp h)⟩
  let qK (q : G ⧸ K) : Finset G := q.liftOn' (fun h ↦ Finset.univ.image fun k : K ↦ h * k.1 * h⁻¹)
    fun a b hab ↦ by
      let k₀ : K := ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
      have hk₀ : a * k₀.1 = b := by simp [k₀]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k₀⁻¹ * k * k₀, K.mul_mem (K.mul_mem (K.inv_mem k₀.2) k.2) k₀.2⟩, ?_⟩
        simp only [Subgroup.coe_inv, ← hk₀]; group
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k₀ * k * k₀⁻¹, K.mul_mem (K.mul_mem k₀.2 k.2) (K.inv_mem k₀.2)⟩, ?_⟩
        simp only [Subgroup.coe_inv, ← hk₀]; group
  have h1mem (q : G ⧸ K) : (1 : G) ∈ qK q := by
    induction q using Quotient.inductionOn' with | _ h =>
    exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩
  have hcard (q : G ⧸ K) : (qK q \ {1}).card ≤ Fintype.card K - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 (h1mem q)), Finset.card_singleton]
    refine Nat.sub_le_sub_right ?_ 1
    induction q using Quotient.inductionOn' with | _ h =>
    exact (Finset.card_image_le).trans (by simp)
  have hsub : (Finset.univ : Finset G) ⊆ insert 1 (Finset.univ.biUnion fun q : G ⧸ K ↦ qK q \ {1}) := by
    intro g _; by_cases hg1 : g = 1
    · subst hg1; exact Finset.mem_insert_self _ _
    · obtain ⟨h, hh⟩ := hcov g
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨QuotientGroup.mk h, Finset.mem_univ _,
        Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨⟨h⁻¹ * g * h, hh⟩, Finset.mem_univ _, by group⟩,
          by simpa using hg1⟩⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hle2 := hle.trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ hcard q)) 1)
  simp only [Finset.card_univ, Finset.sum_const, smul_eq_mul] at hle2
  have hprod : Fintype.card (G ⧸ K) * Fintype.card K = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, mul_comm]; exact K.card_mul_index
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have hstep : Fintype.card G ≤ Fintype.card (G ⧸ K) * (Fintype.card K - 1) + 1 := hle2
  zify [Nat.one_le_iff_ne_zero.2 hpos.ne'] at hstep hprod
  nlinarith [show (1 : ℤ) < Fintype.card (G ⧸ K) from by
    exact_mod_cast (by rwa [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card])]

def resLeftRegularIso {D G : Type} [Group D] [Group G] (f : D →* G) (hf : Function.Bijective f) :
    Rep.res f (Rep.leftRegular ℤ G) ≅ Rep.leftRegular ℤ D :=
  let e := MulEquiv.ofBijective f hf
  Rep.mkIso <| .mk
    (LinearEquiv.ofLinearMap (MonoidAlgebra.mapDomainAlgHom ℤ ℤ e.symm.toMonoidHom).toLinearMap
      (MonoidAlgebra.mapDomainAlgHom ℤ ℤ e.toMonoidHom).toLinearMap
      ((MonoidAlgebra.basis D ℤ).ext fun x ↦ by simp [MonoidAlgebra.basis_apply])
      ((MonoidAlgebra.basis G ℤ).ext fun x ↦ by simp [MonoidAlgebra.basis_apply]))
    fun d ↦ (MonoidAlgebra.basis G ℤ).ext fun x ↦ by
      simp [MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
        show e.symm (f d) = d from e.symm_apply_apply d]

def rightMulLeftRegular (G : Type) [Group G] (r : MonoidAlgebra ℤ G) :
    Rep.leftRegular ℤ G ⟶ Rep.leftRegular ℤ G :=
  Rep.ofHom ⟨LinearMap.mulRight ℤ r, fun g ↦ (MonoidAlgebra.basis G ℤ).ext fun x ↦ by
    have hact (y : MonoidAlgebra ℤ G) : (Representation.ofMulAction ℤ G G g) y = MonoidAlgebra.single g 1 * y := by
      induction y using MonoidAlgebra.induction_on with
      | of a => simp [Representation.ofMulAction_single, MonoidAlgebra.single_mul_single]
      | add x₁ x₂ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
      | smul r x h => simp only [map_smul, h, mul_smul_comm]
    have h1 : (LinearMap.mulRight ℤ r ∘ₗ (Representation.ofMulAction ℤ G G) g) (MonoidAlgebra.single x 1) =
        ((Representation.ofMulAction ℤ G G) g (MonoidAlgebra.single x 1)) * r := rfl
    have h2 : ((Representation.ofMulAction ℤ G G) g ∘ₗ LinearMap.mulRight ℤ r) (MonoidAlgebra.single x 1) =
        (Representation.ofMulAction ℤ G G g) (MonoidAlgebra.single x 1 * r) := rfl
    simp only [MonoidAlgebra.basis_apply]
    rw [h1, h2, hact, hact, mul_assoc]⟩

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma shortExact_coind {D : Subgroup (GalG F H)} (S : ShortComplex (Rep ℤ D))
    (hS : S.ShortExact) : (S.map (Rep.coindFunctor ℤ D.subtype)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact hS.map (Rep.coindFunctor ℤ D.subtype)

lemma rep_hom_comp_apply {G : Type*} [Monoid G] {A B C : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ C)
    (x : A.V) : (f ≫ g).hom x = g.hom (f.hom x) := rfl

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma shortExact_pi {ι : Type} (A B C : ι → Rep ℤ (GalG F H))
    (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i) (hfg : ∀ i, f i ≫ g i = 0)
    (hS : ∀ i, (ShortComplex.mk (f i) (g i) (hfg i)).ShortExact) :
    (ShortComplex.mk (Rep.piMap f) (Rep.piMap g)
      (Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ by
        rw [rep_hom_comp_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply]
        exact congr($(hfg i).hom (x i)))).ShortExact :=
  Rep.shortExact_pi (fun i ↦ ShortComplex.mk (f i) (g i) (hfg i)) hS

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma shortExact_biprodLeft {J₀ V₀ W K : Rep ℤ (GalG F H)} {f : J₀ ⟶ V₀} {g : V₀ ⟶ W}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) :
    (ShortComplex.mk (biprod.map f (𝟙 K)) (biprod.fst ≫ g)
      (by rw [← Category.assoc, biprod.map_fst, Category.assoc, hfg, comp_zero])).ShortExact := by
  have : Mono f := hS.mono_f
  have : Epi g := hS.epi_g
  have hmono : Mono (biprod.map f (𝟙 K)) := ⟨fun {Z} a b hab ↦ biprod.hom_ext _ _
    (by rw [← cancel_mono f, Category.assoc, Category.assoc, ← biprod.map_fst, ← Category.assoc,
      ← Category.assoc, hab])
    (by simpa using congrArg (· ≫ biprod.snd) hab)⟩
  have hepi : Epi (biprod.fst ≫ g) :=
    have : Epi ((biprod.inl : V₀ ⟶ V₀ ⊞ K) ≫ biprod.fst ≫ g) := by
      rw [← Category.assoc, biprod.inl_fst, Category.id_comp]; exact this
    epi_of_epi_fac (show (biprod.inl : V₀ ⟶ V₀ ⊞ K) ≫ biprod.fst ≫ g = g by
      rw [← Category.assoc, biprod.inl_fst, Category.id_comp])
  have hzero : biprod.map f (𝟙 K) ≫ (biprod.fst ≫ g) = 0 := by
    rw [← Category.assoc, biprod.map_fst, Category.assoc, hfg, comp_zero]
  have hex : (ShortComplex.mk (biprod.map f (𝟙 K)) (biprod.fst ≫ g) hzero).Exact := by
    rw [Rep.exact_iff_function_exact]
    intro y
    let fst : V₀ ⊞ K ⟶ V₀ := biprod.fst
    let snd : V₀ ⊞ K ⟶ K := biprod.snd
    let inlV : V₀ ⟶ V₀ ⊞ K := biprod.inl
    let inrV : K ⟶ V₀ ⊞ K := biprod.inr
    let inlJ : J₀ ⟶ J₀ ⊞ K := biprod.inl
    let inrJ : K ⟶ J₀ ⊞ K := biprod.inr
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ by subst hx; exact congr($(hzero).hom x)⟩
    have hy0 : g.hom (fst.hom y) = 0 := by
      change (fst ≫ g).hom y = 0 at hy
      simpa [Rep.hom_comp] using hy
    obtain ⟨x₀, hx₀⟩ := ((Rep.exact_iff_function_exact _).1 hS.exact (fst.hom y)).1 hy0
    refine ⟨inlJ.hom x₀ + inrJ.hom (snd.hom y), ?_⟩
    have hsplit (z : (V₀ ⊞ K).V) : inlV.hom (fst.hom z) + inrV.hom (snd.hom z) = z := by
      have htot : (fst ≫ inlV + snd ≫ inrV : V₀ ⊞ K ⟶ V₀ ⊞ K) = 𝟙 _ := biprod.total
      have h := congr($(htot).hom z)
      simpa [Rep.add_hom, Rep.hom_comp] using h
    have hfst : fst.hom ((biprod.map f (𝟙 K)).hom (inlJ.hom x₀ + inrJ.hom (snd.hom y))) = fst.hom y := by
      calc fst.hom ((biprod.map f (𝟙 K)).hom (inlJ.hom x₀ + inrJ.hom (snd.hom y)))
          = ((inlJ ≫ biprod.map f (𝟙 K) ≫ fst).hom x₀) +
            ((inrJ ≫ biprod.map f (𝟙 K) ≫ fst).hom (snd.hom y)) := by
              simp [map_add, Rep.hom_comp]
        _ = fst.hom y := by simp [inlJ, inrJ, fst, hx₀]
    have hsnd : snd.hom ((biprod.map f (𝟙 K)).hom (inlJ.hom x₀ + inrJ.hom (snd.hom y))) = snd.hom y := by
      calc snd.hom ((biprod.map f (𝟙 K)).hom (inlJ.hom x₀ + inrJ.hom (snd.hom y)))
          = ((inlJ ≫ biprod.map f (𝟙 K) ≫ snd).hom x₀) +
            ((inrJ ≫ biprod.map f (𝟙 K) ≫ snd).hom (snd.hom y)) := by
              simp [map_add, Rep.hom_comp]
        _ = snd.hom y := by simp [inlJ, inrJ, snd]
    rw [← hsplit ((biprod.map f (𝟙 K)).hom (inlJ.hom x₀ + inrJ.hom (snd.hom y))), hfst, hsnd, hsplit y]
  exact ShortComplex.ShortExact.mk' hex hmono hepi

omit [NumberField F] [NumberField H] [IsGalois F H] in
def sumPi {ι : Type*} [Fintype ι] (M : ι → Rep ℤ (GalG F H))
    {N : Rep ℤ (GalG F H)} (f : ∀ i, M i ⟶ N) : Rep.pi M ⟶ N :=
  ∑ i : ι, Rep.piProj M i ≫ f i

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma sumPi_hom_apply {ι : Type*} [Fintype ι] (M : ι → Rep ℤ (GalG F H))
    {N : Rep ℤ (GalG F H)} (f : ∀ i, M i ⟶ N) (x : (Rep.pi M).V) :
    (sumPi F H M f).hom x = ∑ i : ι, (f i).hom (x i) := by
  classical
  have hs (t : Finset ι) : (∑ i ∈ t, Rep.piProj M i ≫ f i).hom x = ∑ i ∈ t, (f i).hom (x i) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Rep.add_hom]
      change (Rep.piProj M a ≫ f a).hom x + (∑ i ∈ t, Rep.piProj M i ≫ f i).hom x = _
      rw [rep_hom_comp_apply, Rep.piProj_hom_apply, ih]
  exact hs Finset.univ

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma sumPi_single {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → Rep ℤ (GalG F H))
    {N : Rep ℤ (GalG F H)} (f : ∀ i, M i ⟶ N) (i : ι) (m : (M i).V) :
    (sumPi F H M f).hom (Pi.single i m) = (f i).hom m := by
  have hsum (s : Finset ι) (x : (Rep.pi M).V) :
      (∑ j ∈ s, Rep.piProj M j ≫ f j).hom x = ∑ j ∈ s, (f j).hom (x j) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Rep.add_hom]
      change (Rep.piProj M a ≫ f a).hom x + (∑ j ∈ s, Rep.piProj M j ≫ f j).hom x = _
      rw [ih]; erw [Rep.hom_comp]; change (f a).hom ((Rep.piProj M a).hom x) + _ = _
      rw [Rep.piProj_hom_apply]
  rw [sumPi, hsum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma shortExact_res {D₁ D₂ : Type} [Group D₁] [Group D₂] (f : D₁ →* D₂)
    (S : ShortComplex (Rep ℤ D₂)) (hS : S.ShortExact) :
    (S.map (Rep.resFunctor f)).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((Rep.exact_iff_function_exact _).2 ((Rep.exact_iff_function_exact S).1 hS.exact))
    ((Rep.mono_iff_injective _).2 ((Rep.mono_iff_injective S.f).1 hS.mono_f))
    ((Rep.epi_iff_surjective _).2 ((Rep.epi_iff_surjective S.g).1 hS.epi_g))

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma isZero_res_res_of_bijective {D₁ D₂ : Type} [Group D₁] [Group D₂]
    [Fintype D₁] [Fintype D₂] (f : D₁ →* D₂) (hf : Function.Bijective f) (M : Rep ℤ D₂)
    (hM : ∀ (S : Subgroup D₂) [Fintype S] (n : ℤ), IsZero (tateCohomology (Rep.res S.subtype M) n))
    (U : Subgroup D₁) [Fintype U] (n : ℤ) :
    IsZero (tateCohomology (Rep.res U.subtype (Rep.res f M)) n) := by
  classical
  let U' : Subgroup D₂ := U.map f
  let : Finite U' := Subtype.finite
  let : Fintype U' := Fintype.ofFinite U'
  let e : U ≃* U' :=
    { toFun := fun u ↦ ⟨f u.1, u.1, u.2, rfl⟩
      invFun := fun u' ↦ ⟨(Equiv.ofBijective f hf).symm u'.1, by
        obtain ⟨u, hu, hfu⟩ := u'.2
        rw [← hfu]
        have heq : (Equiv.ofBijective f hf).symm (f u) = u :=
          (Equiv.ofBijective f hf).symm_apply_apply u
        rwa [heq]⟩
      left_inv := fun u ↦ Subtype.ext ((Equiv.ofBijective f hf).symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext ((Equiv.ofBijective f hf).apply_symm_apply u'.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul f _ _) }
  have hinter : (Rep.res U.subtype (Rep.res f M)).ρ.IsIntertwiningMap
      ((Rep.res U'.subtype M).ρ.comp (e : U →* U')) (LinearEquiv.refl ℤ M.V : M.V →ₗ[ℤ] M.V) :=
    ⟨fun _ _ ↦ rfl⟩
  exact (hM U' n).of_iso (TauCeti.TateCohomology.mapIso hinter n)

omit [NumberField F] [NumberField H] [IsGalois F H] in
def biprodIsoPi (A B : Rep ℤ (GalG F H)) :
    A ⊞ B ≅ Rep.pi (Bool.rec A B) :=
  let M : Bool → Rep ℤ (GalG F H) := Bool.rec A B
  let fwd : A ⊞ B ⟶ Rep.pi M :=
    Rep.piLift fun b ↦ match b with | false => biprod.fst | true => biprod.snd
  let inv : Rep.pi M ⟶ A ⊞ B := biprod.lift (Rep.piProj M false) (Rep.piProj M true)
  ⟨fwd, inv,
    biprod.hom_ext _ _
      (by rw [Category.assoc, biprod.lift_fst, Category.id_comp]; exact Rep.piLift_piProj _ false)
      (by rw [Category.assoc, biprod.lift_snd, Category.id_comp]; exact Rep.piLift_piProj _ true),
    Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun b ↦ by
      have hproj : (inv ≫ fwd) ≫ Rep.piProj M b = Rep.piProj M b := by
        rw [Category.assoc, Rep.piLift_piProj]
        cases b
        · exact biprod.lift_fst _ _
        · exact biprod.lift_snd _ _
      have hx : ((inv ≫ fwd) ≫ Rep.piProj M b).hom x = (Rep.piProj M b).hom x :=
        congrArg (fun f ↦ f.hom x) hproj
      rw [rep_hom_comp_apply, Rep.piProj_hom_apply, Rep.piProj_hom_apply] at hx
      exact hx⟩

lemma epi_sum_coindAugIdeal (S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal)
    (W : InfinitePlace F ⊕ S' → Rep ℤ (GalG F H))
    (θ : ∀ i, W i ⟶ augIdeal F H)
    (hfin : ∀ v : S', ∃ w : HeightOneSpectrum (𝓞 H), ∃ (_ : w.asIdeal.LiesOver v.1.asIdeal),
      Subgroup.closure { g : GalG F H |
        ∃ x : (W (.inr v)).V, (θ (.inr v)).hom x =
          TauCeti.AugmentationIdeal.singleSub ℤ (GalG F H) 1 g } ≥
        MulAction.stabilizer (GalG F H) w.asIdeal) :
    Epi (sumPi F H W θ) := by
  classical
  let f := sumPi F H W θ
  let K : Subgroup (GalG F H) :=
    { carrier := { g : GalG F H |
        ∃ x : (Rep.pi W).V, f.hom x = TauCeti.AugmentationIdeal.singleSub ℤ (GalG F H) 1 g }
      one_mem' := ⟨0, by simp [TauCeti.AugmentationIdeal.singleSub_one]⟩
      mul_mem' := fun {a b} ⟨xa, hxa⟩ ⟨xb, hxb⟩ ↦ ⟨(Rep.pi W).ρ a xb + xa, by
        rw [map_add, Rep.hom_comm_apply, hxb, hxa, TauCeti.AugmentationIdeal.ρ_singleSub,
          sub_add_cancel]⟩
      inv_mem' := fun {a} ⟨x, hx⟩ ↦ ⟨-(Rep.pi W).ρ a⁻¹ x, by
        rw [map_neg, Rep.hom_comm_apply, hx, TauCeti.AugmentationIdeal.ρ_singleSub, inv_mul_cancel,
          TauCeti.AugmentationIdeal.singleSub_one, zero_sub, neg_neg]⟩ }
  have hK : K = ⊤ := jordan_eq_top K fun σ ↦ by
    obtain ⟨v, hvS', w₀, hw₀_lo, hσw₀⟩ := hcov σ
    obtain ⟨w, hw_lo, hstab⟩ := hfin ⟨v, hvS'⟩
    obtain ⟨h, hh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w.asIdeal (GalG F H)
    refine ⟨h⁻¹, ?_⟩
    have hmem : (h⁻¹)⁻¹ * σ * h⁻¹ ∈ MulAction.stabilizer (GalG F H) w.asIdeal := by
      change ((h⁻¹)⁻¹ * σ * h⁻¹) • w.asIdeal = w.asIdeal
      rw [inv_inv, mul_smul, mul_smul, ← hh, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hσw₀]
    exact (Subgroup.closure_le (K := K)).mpr (by
      rintro g ⟨x, hx⟩
      exact ⟨Pi.single (.inr ⟨v, hvS'⟩) x,
        (sumPi_single F H W θ (.inr ⟨v, hvS'⟩) x).trans hx⟩) (hstab hmem)
  rw [Rep.epi_iff_surjective]
  intro y
  have htop := TauCeti.AugmentationIdeal.span_range_singleSub_eq_top ℤ (GalG F H) (σ := id) (by simp)
  have hmem : (augIdeal F H).ρ.asModuleEquiv.symm y ∈ Submodule.span (MonoidAlgebra ℤ (GalG F H))
      (Set.range fun g : GalG F H ↦ (augIdeal F H).ρ.asModuleEquiv.symm
        (TauCeti.AugmentationIdeal.singleSub ℤ (GalG F H) 1 (id g))) := by
    rw [htop]; trivial
  have hspan : ∀ z ∈ Submodule.span (MonoidAlgebra ℤ (GalG F H))
      (Set.range fun g : GalG F H ↦ (augIdeal F H).ρ.asModuleEquiv.symm
        (TauCeti.AugmentationIdeal.singleSub ℤ (GalG F H) 1 (id g))),
      ∃ x : (Rep.pi W).V, f.hom x = (augIdeal F H).ρ.asModuleEquiv z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g, rfl⟩ := h
      exact (show id g ∈ K from hK.symm ▸ Subgroup.mem_top (id g)).imp fun x hx ↦ hx.trans
        ((augIdeal F H).ρ.asModuleEquiv.apply_symm_apply _).symm
    | zero => exact ⟨0, (map_zero f.hom).trans (map_zero _).symm⟩
    | add _ _ _ _ hx₁ hx₂ =>
      obtain ⟨x₁, h₁⟩ := hx₁; obtain ⟨x₂, h₂⟩ := hx₂
      exact ⟨x₁ + x₂, (map_add f.hom x₁ x₂).trans (by rw [h₁, h₂, map_add])⟩
    | smul r a _ ha =>
      obtain ⟨x, hx⟩ := ha
      have hsmul : ∀ r' : MonoidAlgebra ℤ (GalG F H),
          ∃ x' : (Rep.pi W).V, f.hom x' = (augIdeal F H).ρ.asModuleEquiv (r' • a) := by
        intro r'
        induction r' using MonoidAlgebra.induction_linear with
        | zero => exact ⟨0, by rw [zero_smul, map_zero, map_zero]⟩
        | add r₁ r₂ hr₁ hr₂ =>
          obtain ⟨x₁, h₁⟩ := hr₁; obtain ⟨x₂, h₂⟩ := hr₂
          exact ⟨x₁ + x₂, (map_add f.hom x₁ x₂).trans (by rw [h₁, h₂, add_smul, map_add])⟩
        | single g c =>
          have hone : ∃ x₁ : (Rep.pi W).V, f.hom x₁ =
              (augIdeal F H).ρ.asModuleEquiv (MonoidAlgebra.single g (1 : ℤ) • a) := by
            refine ⟨(Rep.pi W).ρ g x, ?_⟩
            rw [Rep.hom_comm_apply, hx, Representation.asModuleEquiv_map_smul,
              Representation.asAlgebraHom_single_one]
          obtain ⟨x₁, hx₁⟩ := hone
          have hzsmul : ∀ n : ℤ, ∃ xn : (Rep.pi W).V, f.hom xn =
              (augIdeal F H).ρ.asModuleEquiv (MonoidAlgebra.single g n • a) := by
            intro n
            induction n using Int.induction_on with
            | zero => exact ⟨0, by simp [map_zero]⟩
            | succ k ih =>
              obtain ⟨xk, hxk⟩ := ih
              refine ⟨xk + x₁, (map_add f.hom xk x₁).trans ?_⟩
              rw [hxk, hx₁, ← map_add, ← add_smul, ← MonoidAlgebra.single_add]
            | pred k ih =>
              obtain ⟨xk, hxk⟩ := ih
              refine ⟨xk - x₁, (map_sub f.hom xk x₁).trans ?_⟩
              rw [hxk, hx₁, ← map_sub, ← sub_smul, ← MonoidAlgebra.single_sub]
          exact hzsmul c
      exact hsmul r
  obtain ⟨x, hx⟩ := hspan _ hmem
  exact ⟨x, hx.trans ((augIdeal F H).ρ.asModuleEquiv.apply_symm_apply y)⟩

end Lib.BrumerStark.RitterWeiss
