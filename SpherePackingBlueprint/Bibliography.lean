import VersoManual.Bibliography
import VersoBlueprint.Cite

open Verso.Genre.Manual.Bibliography

@[bib "Via2017"]
def Via2017 : Citable := .article
  {
    title := inlines!"The sphere packing problem in dimension 8"
    authors := #[inlines!"Maryna S. Viazovska"]
    journal := inlines!"Annals of Mathematics"
    year := 2017
    month := none
    volume := inlines!"185"
    number := inlines!"3"
    pages := some (991, 1015)
    url := none
  }

@[bib "ElkiesCohn"]
def ElkiesCohn : Citable := .article
  {
    title := inlines!"New upper bounds on sphere packings I"
    authors := #[inlines!"Henry Cohn", inlines!"Noam Elkies"]
    journal := inlines!"Annals of Mathematics"
    year := 2003
    month := none
    volume := inlines!"157"
    number := inlines!"2"
    pages := some (689, 714)
    url := none
  }

@[bib "CohnICM"]
def CohnICM : Citable := .inProceedings
  {
    title := inlines!"The work of Maryna Viazovska"
    authors := #[inlines!"Henry Cohn"]
    year := 2023
    booktitle := inlines!"Proceedings of the International Congress of Mathematicians 2022, Vol. 1, pp. 82–105"
    editors := none
    series := some (inlines!"EMS Press")
    url := none
  }

@[bib "first.course"]
def first_course : Citable := .inProceedings
  {
    title := inlines!"A First Course in Modular Forms"
    authors := #[inlines!"Fred Diamond", inlines!"Jerry Shurman"]
    year := 2005
    booktitle := inlines!"Graduate Texts in Mathematics"
    editors := none
    series := none
    url := none
  }

@[bib "Lee"]
def Lee : Citable := .arXiv
  {
    title := inlines!"Algebraic proof of modular form inequalities for optimal sphere packings"
    authors := #[inlines!"Seewoo Lee"]
    year := 2024
    id := "2406.14659"
  }

@[bib "Serre73"]
def Serre73 : Citable := .inProceedings
  {
    title := inlines!"A Course in Arithmetic"
    authors := #[inlines!"Jean-Pierre Serre"]
    year := 1973
    booktitle := inlines!"Springer New York"
    series := some (inlines!"Graduate Texts in Mathematics")
    url := none
  }

@[bib "Mumford"]
def Mumford : Citable := .inProceedings
  {
    title := inlines!"Tata Lectures on Theta I"
    authors := #[inlines!"David Mumford"]
    year := 1983
    booktitle := inlines!"Progress in Mathematics"
    editors := none
    series := some (inlines!"Birkhäuser")
    url := none
  }
