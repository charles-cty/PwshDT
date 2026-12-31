# Erase only after checking. Keep a null argument slot for erased inputs:
# a polymorphic callee must have the same arity at every instantiation.
function ConvertTo-Runtime($term, $erase) {
    if ($erase[$term]) { return $erased }
    $parts = $term.Kids
    switch ($term.Kind) {
        Var { $term }
        Const {
            $sym = $term.Data
            if (!$code[$sym]) {
                $decl = $world[$sym]
                if ($decl.Kind -eq 'Def') {
                    $code[$sym] = ConvertTo-Runtime $decl.Body $decl.Erase
                } else {
                    $binders = (Get-Telescope $decl.Type).Binders
                    $fields = @(foreach ($field in ($binders | Select-Object -Skip $decl.Offset)) {
                        $field.Variable
                    })
                    $pack = New-Node Pack $decl $fields
                    $code[$sym] = New-Abstraction Lam $binders $pack
                }
            }
            $term
        }
        Lam {
            $body = ConvertTo-Runtime $parts[1] $erase
            New-Node Lam $term.Data @($erased, $body)
        }
        { $_ -in 'Let','App' } {
            $first = ConvertTo-Runtime $parts[0] $erase
            $second = ConvertTo-Runtime $parts[1] $erase
            New-Node $term.Kind $term.Data @($first, $second)
        }
        Elim {
            $family = $world[$term.Data.Family]
            if (!$family.Sort) {
                # Only empty and fieldless singleton proofs can eliminate into data.
                if (!$family.Constructors.Length) { return New-Node Unreachable $null }
                return ConvertTo-Runtime $parts[2] $erase
            }
            $major = ConvertTo-Runtime $parts[0] $erase
            $branches = @(foreach ($branch in ($parts | Select-Object -Skip 2)) {
                ConvertTo-Runtime $branch $erase
            })
            New-Node Elim $term.Data (@($major, $erased) + $branches)
        }
    }
}
