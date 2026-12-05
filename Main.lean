import Graphplay

/-- Entry point of the `graphplay` executable: prints a banner confirming that the
`Graphplay` library is linked. -/
def main : IO Unit :=
  IO.println "graphplay: library loaded"
