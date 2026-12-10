module

/-- A helper proved with the banned `Nat.add_comm`: citing it reaches the ban. -/
public theorem helper_comm : ∀ a b : Nat, a + b = b + a := fun a b => Nat.add_comm a b
